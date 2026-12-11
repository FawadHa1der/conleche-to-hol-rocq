"""Synthetic child-pipe backend. Never starts a subprocess or reads /proc."""
import importlib.util
from pathlib import Path
import types
import unittest

HERE = Path(__file__).absolute().parent
spec = importlib.util.spec_from_file_location('reader_bridge_fixture', HERE / 'metadata_reader_v2.py')
m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m)


class Stream:
    def __init__(self, number): self.number = number; self.closed = False
    def fileno(self): return self.number
    def close(self): self.closed = True


class Process:
    def __init__(self, code=0):
        self.stdin, self.stdout, self.stderr = Stream(10), Stream(11), Stream(12)
        self.code = code; self.killed = False; self.waited = False
    def poll(self): return self.code if self.waited else None
    def wait(self, timeout=None): self.waited = True; return self.code
    def kill(self): self.killed = True; self.code = -9


class Selector:
    def __init__(self): self.rows = {}; self.closed = False
    def register(self, stream, event, label): self.rows[stream] = types.SimpleNamespace(fileobj=stream, data=label)
    def unregister(self, stream): del self.rows[stream]
    def get_map(self): return self.rows
    def select(self, timeout): return [(row, 0) for row in list(self.rows.values())]
    def close(self): self.closed = True


class BridgeTests(unittest.TestCase):
    def setUp(self):
        self.original = {name: getattr(m, name) for name in ('subprocess', 'selectors', 'os', 'time', 'MAX_HELPER_STDOUT')}
        self.process = Process(); self.written = bytearray(); self.reads = {11: bytearray(b'{"complete":true}\n'), 12: bytearray()}
        self.popen_arguments = None
        def popen(*args, **kwargs):
            self.popen_arguments = (args, kwargs); return self.process
        def write(fd, raw):
            self.assertEqual(fd, 10); count = min(len(raw), 3); self.written.extend(raw[:count]); return count
        def read(fd, count):
            raw = self.reads[fd]; value = bytes(raw[:count]); del raw[:count]; return value
        m.subprocess = types.SimpleNamespace(Popen=popen, PIPE=object())
        m.selectors = types.SimpleNamespace(DefaultSelector=Selector, EVENT_WRITE=2, EVENT_READ=1)
        m.os = types.SimpleNamespace(set_blocking=lambda *a: None, write=write, read=read)
        self.now = 0
        def now(): self.now += 0.001; return self.now
        m.time = types.SimpleNamespace(monotonic=now)

    def tearDown(self):
        for name, value in self.original.items(): setattr(m, name, value)

    def run_bridge(self): return m._run_child(['/bound/runtime', '/bound/toplevel'], {'ONLY': 'selected'}, '/bound/cwd', [b'ABC', b'DEFGH', b'\0'])

    def test_complete_short_writes_and_raw_stdout(self):
        result = self.run_bridge()
        self.assertEqual(self.written, b'ABCDEFGH\0')
        self.assertEqual(result, {'stdout': b'{"complete":true}\n', 'stderr': b'', 'returncode': 0, 'input_complete': True})
        kwargs = self.popen_arguments[1]
        self.assertFalse(kwargs['start_new_session'])
        self.assertTrue(kwargs['close_fds'])
        self.assertEqual(kwargs['env'], {'ONLY': 'selected'})
        self.assertFalse(self.process.killed)

    def test_nonzero_exit_retains_complete_stdout_and_stderr(self):
        self.process.code = 7; self.reads[12] = bytearray(b'actual diagnostic\n')
        with self.assertRaises(m.HelperFailure) as caught: self.run_bridge()
        self.assertEqual(caught.exception.returncode, 7)
        self.assertEqual(caught.exception.stdout, b'{"complete":true}\n')
        self.assertEqual(caught.exception.stderr, b'actual diagnostic\n')

    def test_success_with_stderr_is_refused(self):
        self.reads[12] = bytearray(b'warning')
        with self.assertRaises(m.HelperFailure) as caught: self.run_bridge()
        self.assertEqual(caught.exception.returncode, 0)
        self.assertEqual(caught.exception.stderr, b'warning')

    def test_stdout_bound_stops_only_owned_popen(self):
        m.MAX_HELPER_STDOUT = 4
        with self.assertRaisesRegex(m.HelperFailure, 'retained prefix') as caught: self.run_bridge()
        self.assertEqual(len(caught.exception.stdout), 5)
        self.assertTrue(self.process.killed)
        self.assertTrue(all(stream.closed for stream in (self.process.stdin, self.process.stdout, self.process.stderr)))

    def test_broken_input_pipe_is_not_success(self):
        def broken(*args): raise BrokenPipeError('fixture')
        m.os.write = broken
        with self.assertRaisesRegex(m.HelperFailure, 'complete raw input'): self.run_bridge()
        self.assertTrue(self.process.killed)

    def test_collection_exception_retains_already_read_bytes(self):
        calls = [0]
        oldread = m.os.read
        def interrupted(fd, count):
            calls[0] += 1
            if calls[0] == 3: raise OSError('synthetic read failure')
            return oldread(fd, count)
        m.os.read = interrupted
        with self.assertRaises(m.HelperFailure) as caught: self.run_bridge()
        self.assertEqual(caught.exception.stdout, b'{"complete":true}\n')
        self.assertTrue(self.process.killed)

    def test_selector_constructor_failure_reaps_owned_child(self):
        def fail(): raise OSError('synthetic selector constructor failure')
        m.selectors.DefaultSelector = fail
        with self.assertRaisesRegex(m.HelperFailure, 'selector constructor failure'):
            self.run_bridge()
        self.assertTrue(self.process.killed)
        self.assertTrue(self.process.waited)


if __name__ == '__main__': unittest.main()
