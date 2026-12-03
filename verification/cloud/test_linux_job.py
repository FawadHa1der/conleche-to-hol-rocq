#!/usr/bin/env python3
"""Synthetic runner regressions: these never launch a proof tool or accept proofs."""
import fcntl
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

import linux_job as job
from rocq_dependencies import uncomment


class MemoryTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        self.proc = self.root / 'proc'
        (self.proc / 'self').mkdir(parents=True)
        (self.proc / 'meminfo').write_text('MemTotal: 40000000 kB\nMemAvailable: 30000000 kB\n')
        (self.proc / 'self/cgroup').write_text('0::/child\n')
        self.cg = self.root / 'cgroup'
        for p in (self.cg, self.cg / 'child'):
            p.mkdir(exist_ok=True)
            (p / 'memory.current').write_text('1000')
            (p / 'memory.max').write_text('max')
            (p / 'memory.high').write_text('max')
            (p / 'memory.events').write_text('oom 0\noom_kill 0\n')

    def tearDown(self):
        self.tmp.cleanup()

    def test_parent_limit(self):
        (self.cg / 'memory.max').write_text('5000')
        self.assertEqual(job.memory_sample(self.proc, self.cg)['effective_headroom_bytes'], 4000)

    def test_child_high(self):
        (self.cg / 'child/memory.high').write_text('3000')
        self.assertEqual(job.memory_sample(self.proc, self.cg)['effective_headroom_bytes'], 2000)

    def test_host_limit(self):
        self.assertEqual(job.memory_sample(self.proc, self.cg)['effective_headroom_bytes'], 30000000 * 1024)

    def test_missing_accounting_fails(self):
        (self.cg / 'memory.current').unlink()
        with self.assertRaises(FileNotFoundError):
            job.memory_sample(self.proc, self.cg)

    def test_v1_fails(self):
        (self.proc / 'self/cgroup').write_text('1:memory:/\n')
        with self.assertRaises(RuntimeError):
            job.memory_sample(self.proc, self.cg)

    def test_escape_fails(self):
        (self.proc / 'self/cgroup').write_text('0::/../escape\n')
        with self.assertRaises(RuntimeError):
            job.memory_sample(self.proc, self.cg)


class RunnerTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)

    def tearDown(self):
        self.tmp.cleanup()

    def run_code(self, code, **overrides):
        options = dict(command=[sys.executable, '-c', code], cwd=self.root,
                       evidence=self.root / 'evidence', inputs=[], outputs=[],
                       timeout=5, rss_cap=job.GIB, reserve=2 * job.GIB,
                       lock=self.root / 'lock', interval=0.02)
        options.update(overrides)
        return job.run(**options)

    def test_success_is_not_acceptance(self):
        path, result = self.run_code('print("executed")')
        self.assertEqual(result['status'], 'command_passed_not_proof_accepted')
        self.assertFalse(result['proof_acceptance'])
        self.assertFalse(result['full_port_complete'])
        self.assertEqual((path / 'command.log').read_text().strip(), 'executed')
        self.assertEqual((path / 'receipt.json').stat().st_mode & 0o222, 0)
        for name, digest in result['evidence_files'].items():
            self.assertEqual(job.sha(path / name), digest)

    def test_nonzero_preserved(self):
        _, result = self.run_code('raise SystemExit(7)')
        self.assertEqual(result['exit_code'], 7)
        self.assertEqual(result['status'], 'command_failed')

    def test_stale_output_refused(self):
        out = self.root / 'old.vo'
        out.write_text('old')
        _, result = self.run_code('print("must not run")', outputs=[out])
        self.assertEqual(result['status'], 'runner_failed')
        self.assertIsNone(result['exit_code'])

    def test_missing_output_fails(self):
        _, result = self.run_code('pass', outputs=[self.root / 'missing.vo'])
        self.assertEqual(result['status'], 'runner_failed')

    def test_changed_input_fails(self):
        source = self.root / 'source.v'
        source.write_text('before')
        _, result = self.run_code('from pathlib import Path;Path("source.v").write_text("after")', inputs=[source])
        self.assertIn('input changed', result['failure'])

    def test_admission_refusal(self):
        with patch.object(job, 'memory_sample', return_value={'effective_headroom_bytes': 0}):
            _, result = self.run_code('print("must not run")')
        self.assertEqual(result['status'], 'admission_refused')
        self.assertIsNone(result['exit_code'])

    def test_lock_refusal(self):
        with (self.root / 'lock').open('w') as guard:
            fcntl.flock(guard, fcntl.LOCK_EX)
            _, result = self.run_code('print("must not run")')
        self.assertEqual(result['status'], 'runner_failed')
        self.assertIsNone(result['exit_code'])

    def test_timeout_kills_ignoring_child(self):
        code = '''import os,signal,time
pid=os.fork()
if pid==0:
 signal.signal(signal.SIGTERM,signal.SIG_IGN)
 open('child','w').write(str(os.getpid()))
 time.sleep(60)
else: time.sleep(60)
'''
        _, result = self.run_code(code, timeout=0.3)
        self.assertEqual(result['status'], 'resource_stopped')
        self.assertIsNone(job.process_info(int((self.root / 'child').read_text())))
        self.assertTrue(any(x['signal'] == 9 for x in result['stop_action']))

    def test_parent_exit_kills_child(self):
        code = '''import os,signal,time
pid=os.fork()
if pid==0:
 signal.signal(signal.SIGTERM,signal.SIG_IGN)
 open('child','w').write(str(os.getpid()))
 time.sleep(60)
else: time.sleep(.1)
'''
        _, result = self.run_code(code)
        self.assertEqual(result['status'], 'runner_failed')
        self.assertIn('live workers', result['failure'])
        self.assertIsNone(job.process_info(int((self.root / 'child').read_text())))

    def test_session_escape_refused_and_cleaned(self):
        code = '''import os,time
pid=os.fork()
if pid==0:
 os.setsid()
 open('child','w').write(str(os.getpid()))
 time.sleep(60)
else: time.sleep(60)
'''
        _, result = self.run_code(code)
        self.assertEqual(result['status'], 'runner_failed')
        self.assertIn('escaped', result['failure'])
        self.assertIsNone(job.process_info(int((self.root / 'child').read_text())))

    def test_invalid_interval(self):
        with self.assertRaises(ValueError):
            self.run_code('pass', interval=-1)


class DependencyTests(unittest.TestCase):
    def test_nested_comments_and_strings(self):
        source = '(* a (* b *) c *) "From ConLeche Require Import Fake." From ConLeche Require Import Real.'
        self.assertNotIn('Fake', uncomment(source))
        self.assertIn('Real', uncomment(source))


if __name__ == '__main__':
    unittest.main(verbosity=2)
