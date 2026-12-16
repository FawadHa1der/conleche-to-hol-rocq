"""Exercise only synthetic drivers inside an isolated temporary directory."""
from contextlib import chdir
import hashlib
import json
import os
from pathlib import Path
import shlex
import signal
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import driver_exit as monitor


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


class DriverExit(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name).resolve()
        native = root / 'native'
        native.mkdir()
        self.enterContext(chdir(root))
        self.enterContext(patch.multiple(monitor, ROOT=root, NATIVE=native))
        self.out = root / 'verification/cloud/evidence/sample-v1'
        self.out.mkdir(parents=True)
        self.log = self.out / 'driver.log'
        self.build = native / self.out.name
        self.driver = next(iter(monitor.RESULT))
        self.args = [sys.executable, '-B', '-u', self.driver, '--plan', 'file with spaces',
                     '--build', str(self.build)]
        # Copy only the monitor. Neither real driver is available in this fixture.
        wrapper = Path(monitor.MONITOR)
        wrapper.write_text(Path(monitor.__file__).read_text().replace(
            "Path('/workspace/.proof-native')", 'Path(' + repr(str(native)) + ')'))
        self.invocation = self.args[:3] + [monitor.MONITOR] + self.args[3:]
        self.launch = self.out / 'launch-tool-return.json'
        self.launch.write_text(json.dumps(dict(
            tool='exec_command', arguments=dict(workdir=str(root), cmd='exec ' + shlex.join(self.invocation)),
            result=dict(session_id=101))))
        Path(self.driver).write_text(
            'import sys, os, json\nfrom pathlib import Path\n'
            'build = Path(sys.argv[-1])\nbuild.mkdir()\n'
            '(build / "result.json").write_text(json.dumps([os.getpid(), sys.orig_argv]))\n'
            'print("first")\nprint("second", file=sys.stderr)\n')

    def test_normal(self):
        subprocess.run(self.invocation, check=True)
        pid, argv = json.loads((self.build / 'result.json').read_text())
        self.assertEqual(argv, self.args)
        end = monitor.verify(self.args)
        self.assertEqual(end['driver_pid'], pid)
        self.assertEqual((end['wait_status'], end['exit_code'], end['signal']), (0, 0, None))
        self.assertEqual(self.log.read_bytes(), b'first\nsecond\n')
        self.assertEqual(end['log_sha256'], sha(self.log))
        self.assertEqual(end['launch_sha256'], sha(self.out / 'driver-start.json'))
        self.assertFalse((self.out / 'terminal-tool-return.json').exists())
        self.assertFalse(end['proof_acceptance'] or end['full_port_complete'])

    def test_exit_143_is_a_normal_return(self):
        Path(self.driver).write_text('raise SystemExit(143)\n')
        self.assertEqual(monitor.run(self.args), 143)
        end = monitor.verify(self.args)
        self.assertEqual((end['wait_status'], end['exit_code'], end['signal']), (143 << 8, 143, None))
        self.assertIsNone(end['result_sha256'])

    def test_driver_finishes_before_launch_record(self):
        self.launch.unlink()
        self.assertEqual(monitor.run(self.args), 0)
        end = json.loads((self.out / 'driver-exit.json').read_bytes())
        self.assertIsNone(end['launch_tool_sha256'])
        self.assertEqual(end['exit_code'], 0)
        self.assertFalse(self.launch.exists())
        with self.assertRaises(FileNotFoundError):
            monitor.verify(self.args)

    def test_child_termination(self):
        Path(self.driver).write_text('import os, signal\nos.kill(os.getpid(), signal.SIGTERM)\n')
        self.assertEqual(monitor.run(self.args), 128 + signal.SIGTERM)
        end = monitor.verify(self.args)
        self.assertTrue(os.WIFSIGNALED(end['wait_status']))
        self.assertIsNone(end['exit_code'])
        self.assertEqual(end['signal'], signal.SIGTERM)

    def test_never_replaces_existing_record(self):
        for name in ('driver.log', 'driver-start.json', 'driver-exit.json'):
            p = self.out / name
            p.write_bytes(b'original')
            with self.assertRaises(ValueError):
                monitor.run(self.args)
            with self.assertRaises(FileExistsError):
                monitor.publish(p, {})
            self.assertEqual(p.read_bytes(), b'original')
            self.assertFalse(self.build.exists())
            p.unlink()
        self.log.symlink_to('absent')
        with self.assertRaises(ValueError):
            monitor.run(self.args)

    def test_no_exec_on_wrong_driver_flags_or_build(self):
        for args in (self.args[:3] + ['other.py'] + self.args[4:], self.args[:-1] + ['../build'],
                     self.args + ['--build', str(self.build)], self.args + ['--check-origins'],
                     self.args + ['--bui=/tmp/other'],
                     self.args[:1] + self.args[2:], self.args[:3] + [list(monitor.RESULT)[1]] + self.args[4:]):
            with self.assertRaises(ValueError):
                monitor.run(args)
        self.assertFalse(self.log.exists())

    def test_compare_available_terminal(self):
        self.assertEqual(monitor.run(self.args), 0)
        path = self.out / 'terminal-tool-return.json'
        for session, code in ((101, 0), (13, 0), (101, 1)):
            path.write_text(json.dumps(dict(tool='write_stdin', arguments=dict(session_id=session),
                                           result=dict(exit_code=code))))
            if session == 101 and code == 0:
                self.assertEqual(monitor.verify(self.args)['exit_code'], 0)
            else:
                with self.assertRaisesRegex(ValueError, 'terminal mismatch'):
                    monitor.verify(self.args)

    def test_hol_argv_and_result(self):
        driver = 'verification/cloud/hol_knot_extension.py'
        Path(driver).write_text(Path(self.driver).read_text().replace('result.json', 'knot-result.json'))
        args = self.args[:3] + [driver, '--execute'] + self.args[-2:]
        launch = json.loads(self.launch.read_bytes())
        launch['arguments']['cmd'] = 'exec ' + shlex.join(args[:3] + [monitor.MONITOR] + args[3:])
        self.launch.write_text(json.dumps(launch))
        self.assertEqual(monitor.run(args), 0)
        self.assertEqual(monitor.verify(args)['result_sha256'], sha(self.build / 'knot-result.json'))

    def test_verify_rejects_changes(self):
        self.assertEqual(monitor.run(self.args), 0)
        monitor.verify(self.args)
        for p in (self.log, self.launch, Path(self.driver), Path(monitor.MONITOR),
                  self.build / 'result.json', self.out / 'driver-start.json'):
            data = p.read_bytes()
            p.write_bytes(data + b' ')
            with self.assertRaises(ValueError):
                monitor.verify(self.args)
            p.write_bytes(data)
        for p, field in ((self.out / 'driver-exit.json', 'driver_pid'), (self.launch, 'tool')):
            data = p.read_bytes()
            item = json.loads(data)
            item[field] = 'changed'
            p.write_text(json.dumps(item))
            with self.assertRaises(ValueError):
                monitor.verify(self.args)
            p.write_bytes(data)
        with self.assertRaises(ValueError):
            monitor.verify(self.args + ['--keep-going'])


if __name__ == '__main__':
    unittest.main()
