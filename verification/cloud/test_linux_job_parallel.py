"""Source equivalence and synthetic file sweeps. No proof-tool invocations."""
import hashlib
import os
from pathlib import Path
import tempfile
import threading
import unittest

import linux_job_parallel as parallel


SERIAL_SHA = 'd6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6'
PARALLEL_SHA = '660522709059b1d6f20ecad7053bcee098923a872f2defff7e86ff02af1b5586'
HELPER_SHA = 'eb4e5893f87799766333ac9e685c9e15d930560447d7f4d34b9c184459bdd6d4'
MIB = 1024 ** 2


class Source(unittest.TestCase):
    def test_only_two_sweeps_and_one_helper_changed(self):
        runner = Path(parallel.__file__).resolve()
        original = runner.with_name('linux_job.py')
        if not original.exists():
            original = Path('/workspace/conleche-to-hol-rocq/verification/cloud/linux_job.py')
        code = runner.read_bytes()
        expected = original.read_bytes()
        self.assertEqual(hashlib.sha256(expected).hexdigest(), SERIAL_SHA)
        self.assertEqual(hashlib.sha256(code).hexdigest(), PARALLEL_SHA)
        start = code.index(b'def _input_sha256(paths):')
        end = code.index(b'def utc():', start)
        self.assertEqual(hashlib.sha256(code[start:end]).hexdigest(), HELPER_SHA)
        code = code[:start] + code[end:]
        for new, old in (
            (b'input_hashes = _input_sha256(source_paths)',
             b'input_hashes = {str(p): sha(p) for p in source_paths}'),
            (b'if _input_sha256(map(Path, input_hashes)) != input_hashes:',
             b'if any(sha(Path(p)) != digest for p, digest in input_hashes.items()):'),
        ):
            self.assertEqual(code.count(new), 1)
            code = code.replace(new, old)
        self.assertEqual(code, expected)


class ObservedPath:
    """Record which thread opens a real file. The supervisor is unchanged."""
    def __init__(self, path, barrier=None, fail=False):
        self.path, self.barrier, self.fail = path, barrier, fail
        self.readers = []

    def stat(self):
        return self.path.stat()

    def __fspath__(self):
        self.readers.append(threading.current_thread())
        if self.barrier is not None:
            self.barrier.wait(timeout=10)
        if self.fail:
            raise OSError('fixture read failure')
        return str(self.path)

    def __str__(self):
        return str(self.path)


class Sweeps(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.paths = []
        for i, size in enumerate([0, MIB, 1, 2*MIB, MIB-1, MIB+1, 2*MIB+1]):
            path = Path(folder.name) / str(i)
            path.write_bytes(bytes([i])*size)
            self.paths.append(path)

    def tearDown(self):
        self.assertFalse([t for t in threading.enumerate() if t.name.startswith('linux-job-sha256')])

    def test_maps_match_direct_sha256_in_order(self):
        for paths in ([], self.paths[::2][:3], self.paths, self.paths[::-1], self.paths*2):
            expected = {str(p): hashlib.sha256(p.read_bytes()).hexdigest() for p in paths}
            self.assertEqual(list(parallel._input_sha256(iter(paths)).items()), list(expected.items()))
            self.assertEqual(parallel._input_sha256(map(Path, expected)), expected)

    def test_size_threshold_and_three_workers(self):
        gate = threading.Barrier(4)
        # Force three large file readers and the caller to overlap.
        observed = [ObservedPath(p, gate if i < 4 else None)
                    for i, p in enumerate([self.paths[i] for i in [4,6,3,5,1,2,0]])]
        parallel._input_sha256(observed)
        workers = set()
        for p in observed:
            thread, = p.readers
            if p.stat().st_size >= MIB:
                self.assertIsNot(thread, threading.current_thread())
                workers.add(thread)
            else:
                self.assertIs(thread, threading.current_thread())
        self.assertEqual(len(workers), 3)
        self.assertFalse(any(worker.is_alive() for worker in workers))

    def test_fresh_sweeps_detect_changes_at_fixed_size_and_time(self):
        before = parallel._input_sha256(self.paths)
        for p in (self.paths[1], self.paths[2]):
            initial = p.stat()
            with p.open('r+b') as f:
                f.seek(-1, os.SEEK_END)
                f.write(b'\xff')
            os.utime(p, ns=(initial.st_atime_ns, initial.st_mtime_ns))
            after = parallel._input_sha256(map(Path, before))
            self.assertEqual([k for k in after if after[k] != before[k]], [str(p)])
            before = after

    def test_failure_in_worker_or_caller(self):
        for i in (1, 2):
            observed = [ObservedPath(p, fail=j == i) for j, p in enumerate(self.paths)]
            with self.assertRaisesRegex(OSError, 'fixture read failure'):
                parallel._input_sha256(observed)
            self.assertFalse(any(t.is_alive() for p in observed for t in p.readers
                                 if t is not threading.current_thread()))
        self.paths[0].unlink()
        with self.assertRaises(FileNotFoundError):
            parallel._input_sha256(self.paths)


if __name__ == '__main__':
    unittest.main()
