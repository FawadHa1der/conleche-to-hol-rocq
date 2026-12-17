"""Synthetic records and a temporary restore destination. No historical files."""
import tempfile
from contextlib import ExitStack, nullcontext
from copy import deepcopy
from io import BytesIO
from pathlib import Path
import tarfile
import unittest
from unittest.mock import Mock, patch

import hol_irun_log_cold as tool
from hol_irun_log_cold import digest

BUILD = Path('/synthetic/private') / tool.NAME
ATTEMPT = str(BUILD / tool.RUNTIME)
LOG = str(tool.RUNTIME / 'command.log')
PAYLOAD = b'IRUN_LOADING\tSource_fueled_run\nStack overflow\n'


def records():
    receipt = dict(**tool.FLAGS, cwd=str(BUILD), status='command_failed',
                   runner_sha256=tool.RUNNER, command=['env', 'ocamlrun'],
                   inputs={str(i): 'pin' for i in range(6650)}, exit_code=2,
                   failure='RuntimeError: nonzero command exit',
                   evidence_files={'request.json': tool.REQUEST, 'admission.json': tool.ADMISSION,
                                   'samples.jsonl': 'samples', 'command.log': tool.LOG_SHA})
    last = {k: receipt[k] for k in ('status', 'command', 'runner_sha256', 'cwd')}
    last.update(label='ocamlrun', outputs={}, receipt_sha256=tool.RECEIPT, attempt=ATTEMPT)
    result = dict(**tool.FLAGS, first=568, last=715, status='incomplete',
                  commands=[dict(status='command_passed_not_proof_accepted') for i in range(138)] + [last],
                  inputs=dict(receipt['inputs']))
    return result, receipt


class FakeTar:
    """No archive on disk, filesystem extraction, compressed data or subprocess."""
    def __init__(self, prefix=tool.NAME):
        self.members = []
        self.payloads = {}
        self.add(prefix, kind=tarfile.DIRTYPE)
        self.add(prefix + '/knot-result.json', b'result')
        self.add(prefix + '/' + str(tool.RUNTIME / 'receipt.json'), b'receipt')
        self.add(prefix + '/' + LOG, PAYLOAD)

    def add(self, name, data=b'', kind=tarfile.REGTYPE):
        m = tarfile.TarInfo(name)
        m.type = kind
        m.size = len(data)
        self.payloads[m] = data
        self.members.append(m)

    def __iter__(self):
        return iter(self.members)

    def extractfile(self, item):
        return BytesIO(self.payloads[item])


class TestRecovery(unittest.TestCase):
    def setUp(self):
        self.expected = {'knot-result.json': digest(b'result'),
                         str(tool.RUNTIME / 'receipt.json'): digest(b'receipt'),
                         LOG: digest(PAYLOAD)}
        stack = ExitStack()
        self.addCleanup(stack.close)
        stack.enter_context(patch.multiple(tool, MEMBERS=4, LOG_BYTES=len(PAYLOAD)))

    def test_restore_readback_and_no_replace(self):
        meta = dict(mode=0o444, atime_ns=1720000000123456789, mtime_ns=1730000000987654321,
                    uid=tool.os.geteuid(), gid=tool.os.getegid())
        with tempfile.TemporaryDirectory() as tmp, tool.directory(Path(tmp)) as parent:
            target = Path(tmp) / tool.cold.LOG
            files = Mock()
            def restore(data):
                def copy(archive, build, expected, live, dest):
                    dest.write(data)
                with patch.object(tool, 'inspect', side_effect=copy), patch.object(tool, 'LOG_SHA', digest(PAYLOAD)):
                    tool.restore(None, BUILD, self.expected, parent, meta, files)

            with self.assertRaisesRegex(ValueError, 'readback'):
                restore(PAYLOAD[:-1])
            self.assertFalse(target.exists())
            files.recheck.assert_not_called()
            restore(PAYLOAD)
            files.recheck.assert_called_once_with()
            inode = target.stat().st_ino
            with self.assertRaises(FileExistsError):
                restore(PAYLOAD)
            self.assertEqual(target.stat().st_ino, inode)
            with target.open('rb') as f:
                self.assertEqual(tool.attrs(f), meta)
                self.assertEqual(f.read(), PAYLOAD)
            self.assertEqual(list(Path(tmp).iterdir()), [target])

    def test_exact_failure(self):
        result, receipt = records()
        files = tool.verify_failure(BUILD, result, receipt)
        self.assertEqual(len(files), 6)
        self.assertEqual(files[LOG], tool.LOG_SHA)
        self.assertNotIn('outputs', receipt)
        self.assertEqual(files['knot-result.json'], tool.RESULT)

    def test_nonfailure_and_mismatched_inputs(self):
        result, receipt = records()
        for change in (dict(status='pass'), dict(proof_acceptance=0), dict(full_port_complete=True),
                       dict(first=569), dict(last=716), dict(commands=result['commands'][1:]),
                       dict(inputs={'different': 'digest'})):
            with self.assertRaises(ValueError):
                tool.verify_failure(BUILD, dict(result, **change), receipt)
        for change in (dict(exit_code=0), dict(exit_code=1), dict(status='runner_failed'),
                       dict(outputs={'product': 'hash'}), dict(runner_sha256='new'),
                       dict(evidence_files=dict(receipt['evidence_files'], **{'command.log': 'other'}))):
            with self.assertRaises(ValueError):
                tool.verify_failure(BUILD, result, dict(receipt, **change))
        for change in (dict(label='compile'), dict(attempt=ATTEMPT + '-other'), dict(receipt_sha256='other')):
            changed = deepcopy(result)
            changed['commands'][-1].update(change)
            with self.assertRaises(ValueError):
                tool.verify_failure(BUILD, changed, receipt)
        result['commands'][1].update(status='command_failed')
        with self.assertRaises(ValueError):
            tool.verify_failure(BUILD, result, receipt)

    def test_fake_stream_compare_and_readback(self):
        for prefix in (tool.NAME, '.', '.proof-native/' + tool.NAME, str(BUILD).lstrip('/')):
            out = BytesIO()
            member = tool.compare(FakeTar(prefix), BUILD, self.expected, BytesIO(PAYLOAD))
            self.assertEqual(member, prefix + '/' + LOG)
            self.assertEqual(member, tool.compare(FakeTar(prefix), BUILD, self.expected, None, out))
            self.assertEqual(out.getvalue(), PAYLOAD)

    def test_mismatched_missing_and_extra_bytes(self):
        for data in (PAYLOAD[:-1], PAYLOAD + b'x', b'x' + PAYLOAD[1:]):
            with self.assertRaises(ValueError):
                tool.compare(FakeTar(), BUILD, self.expected, BytesIO(data))
        for key in self.expected:
            with self.assertRaises(ValueError):
                tool.compare(FakeTar(), BUILD, {**self.expected, key: digest(b'changed')}, None)
        missing = FakeTar()
        missing.members.pop()
        with self.assertRaises(ValueError):
            tool.compare(missing, BUILD, self.expected, None)

    def test_no_unsafe_root_links_or_duplicate_members(self):
        for bad in ('/absolute', '../outside', '/tmp', 'other-build'):
            with self.assertRaises(ValueError):
                tool.compare(FakeTar(bad), BUILD, self.expected, None)
        for path, kind in [('knot-result.json', tarfile.REGTYPE), ('../bad', tarfile.REGTYPE),
                           ('bad//file', tarfile.REGTYPE), ('./bad', tarfile.REGTYPE),
                           ('soft', tarfile.SYMTYPE), ('hard', tarfile.LNKTYPE),
                           ('pipe', tarfile.FIFOTYPE)]:
            fake = FakeTar()
            fake.add(tool.NAME + '/' + path, kind=kind)
            with patch.object(tool, 'MEMBERS', 5), self.assertRaises(ValueError):
                tool.compare(fake, BUILD, self.expected, None)

    def test_truncated_compressed_stream(self):
        handle = Mock()
        handle.stdout = BytesIO(b'')
        handle.wait.return_value = 1
        context = Mock()
        context.__enter__ = Mock(return_value=handle)
        context.__exit__ = Mock(return_value=False)
        with patch.object(tool.subprocess, 'Popen', return_value=context) as process, \
                patch.object(tool.tarfile, 'open') as tar:
            tar.return_value.__enter__.return_value = FakeTar()
            with self.assertRaisesRegex(ValueError, 'zstd failed'):
                tool.inspect(BytesIO(), BUILD, self.expected, None)
            self.assertEqual(process.call_args.args[0], ['/usr/bin/zstd', '-qdc'])

    def test_dry_run_manifest_and_lock(self):
        # No actual input, Git, lock, storage action, or file descriptor.
        with ExitStack() as stack:
            mock = lambda obj, method, **kw: stack.enter_context(patch.object(obj, method, **kw))
            viewer, guard, live = Mock(), Mock(), Mock()
            guard.fileno.return_value = 22
            live.fileno.return_value = 23
            mock(tool, 'Inputs', return_value=viewer)
            viewer.open.side_effect = lambda path, **kw: (44, guard if path == tool.LOCK else live)
            mock(tool, 'directory', return_value=nullcontext(33))
            lock = mock(tool.fcntl, 'flock')
            mock(tool, 'publication')
            mock(tool, 'evidence', return_value=self.expected)
            mock(tool, 'inspect', return_value=LOG)
            mock(tool.cold, 'git_bytes')
            mock(tool.os, 'fstat', return_value=Mock(st_mtime_ns=123, st_gid=tool.os.getegid()))
            mock(tool.os, 'listdir', return_value=['command.log', 'receipt.json'])
            attrs = mock(tool, 'attrs', return_value=dict(
                atime_ns=123, mtime_ns=456, mode=0o444, uid=tool.os.geteuid(), gid=tool.os.getegid()))
            for method in ['unlink', 'link', 'utime', 'fsync']:
                mock(tool.os, method, side_effect=AssertionError('unexpected modification'))
            proposal = tool.operation(BUILD, BUILD.parent, 'plan')
            raw = tool.canonical(proposal)
            viewer.read.return_value = raw
            pin = digest(raw)
            for op in ('retire', 'restore', 'verify'):
                dry = tool.operation(BUILD, BUILD.parent, op, pin)
                self.assertIs(dry['applied'], False)
                self.assertEqual(dry['change_bytes'], len(PAYLOAD) if op == 'retire' else 0)
            with self.assertRaisesRegex(ValueError, 'manifest hash'):
                tool.operation(BUILD, BUILD.parent, 'retire', '0' * 64)
            attrs.return_value = dict(attrs.return_value, mtime_ns=789)
            with self.assertRaisesRegex(ValueError, 'manifest differs'):
                tool.operation(BUILD, BUILD.parent, 'retire', pin)
            lock.side_effect = BlockingIOError
            with self.assertRaises(BlockingIOError):
                tool.operation(BUILD, BUILD.parent, 'plan')

    def test_unsupported_modes_rejected_before_io(self):
        with patch.object(tool, 'Inputs', side_effect=AssertionError('unexpected I/O')):
            for action, pin in [('other', None), ('plan', 'wrong'), ('verify', None),
                                ('restore', None), ('retire', None)]:
                with self.assertRaises(ValueError):
                    tool.operation(BUILD, BUILD, action, pin)


if __name__ == '__main__':
    unittest.main()
