"""Compare both input sweeps on synthetic, memory-backed Linux files only.

Use python3 -B bench_linux_job_parallel.py --repeat 3. Requires 4,800 available
file descriptors and about 510 MiB of free memory. Does not run any command.
"""
import argparse
from contextlib import ExitStack
import hashlib
import json
import os
from pathlib import Path
import statistics
import time

import linux_job_parallel as parallel

MIB = 1024**2
SHAPES = {
    'balanced': [96,78,65,52,45,38,32,24,15,12,8,6,5,3],
    'skewed': [290,57,40,32,15,10,10,8,6,6,3,2],
}


def fixture(sizes, stack):
    # Distinct prefixes over physically populated pages, without writing a build tree.
    block = hashlib.shake_256(b'linux-job-parallel/file-v1').digest(MIB)
    paths = []
    for i, size in enumerate(sizes):
        fd = os.memfd_create('sha256-fixture', os.MFD_CLOEXEC)
        stack.callback(os.close, fd)
        with os.fdopen(fd, 'wb', closefd=False) as f:
            for _ in range(size // MIB):
                f.write(block)
            f.write(block[:size % MIB])
            f.seek(0)
            f.write(i.to_bytes(8, 'little'))
        paths.append(Path('/proc/self/fd') / str(fd))
    return paths


def bench(name, sizes, repeat):
    with ExitStack() as stack:
        paths = fixture(sizes, stack)
        expected = {str(p): parallel.sha(p) for p in paths}
        samples = {'serial': [], 'parallel': []}
        for i in range(repeat):
            for mode in (list(samples) if i % 2 == 0 else reversed(samples)):
                start = time.perf_counter()
                if mode == 'serial':
                    before = {str(p): parallel.sha(p) for p in paths}
                    changed = any(parallel.sha(Path(p)) != h for p,h in before.items())
                else:
                    before = parallel._input_sha256(paths)
                    changed = parallel._input_sha256(map(Path, before)) != before
                elapsed = time.perf_counter() - start
                if changed or list(before.items()) != list(expected.items()):
                    raise ValueError('input sweep mismatch')
                samples[mode].append(elapsed)
    medians = {k: statistics.median(v) for k,v in samples.items()}
    return dict(shape=name, files=len(paths), bytes_per_sweep=sum(sizes), largest_bytes=max(sizes),
                paired_sweep_seconds=samples, medians=medians,
                speedup=medians['serial']/medians['parallel'], ordered_sha256_equal=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repeat', type=int, default=3)
    args = parser.parse_args()
    if args.repeat < 1:
        parser.error('expected a positive repetition count')
    for name, large in SHAPES.items():
        sizes = [n*MIB for n in large] + [65536]*64 + [4096]*4700
        print(json.dumps(bench(name, sizes, args.repeat), sort_keys=True), flush=True)
