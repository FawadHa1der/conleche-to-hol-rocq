"""Wait for the identified linked build, then replace this process with one diagnostic."""
import hashlib
import json
import os
from pathlib import Path
import select
import sys

here = Path(__file__).resolve().parent
root = here.parents[3]
native = root.parent / '.proof-native'
prior = native / 'agua-elf-linked-queue-v2'
driver = root / 'verification/cloud/rocq_incremental.py'


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def wait_prior():
    pid = 134097
    proc = Path('/proc') / str(pid)
    handle = os.pidfd_open(pid)
    try:
        fields = (proc / 'stat').read_text().rsplit(')', 1)[1].split()
        argv = (proc / 'cmdline').read_bytes().decode().rstrip('\0').split('\0')
        require(int(fields[19]) == 4123131 and argv[-2:] == ['--build', str(prior)]
                and Path(argv[3]).resolve(strict=True) == driver, 'different live predecessor')
        print('Waiting for linked build', pid, fields[19], flush=True)
        poller = select.poll()
        poller.register(handle, select.POLLIN)
        poller.poll()
    finally:
        os.close(handle)


def main():
    require(Path.cwd() == root and not (native / here.name).exists(), 'wrong checkout or existing build')
    require(digest(prior / 'identity.json') == '03bdf58b78b531762069ba5e70d3f2d685e9b80dcaba5734e8f99f4e891ce997',
            'different predecessor identity')
    wait_prior()
    record = json.loads((prior / 'result.json').read_bytes())
    require(record['status'] == 'compiled_diagnostic_not_kernel_checked'
            and record['compile_only'] is True and not record['failed_modules'] and not record['blocked_modules']
            and len(record['compiled_modules']) + len(record['reused_modules']) == 5511
            and not any(record[k] for k in ('proof_acceptance','full_port_complete','recursive_kernel_checked')),
            'review predecessor before retry')
    print('Linked result SHA256', digest(prior / 'result.json'), flush=True)
    plan, pins = here / 'inputs/plan.json', here / 'inputs/pins.json'
    require(digest(driver) == 'e884bf82bd5d26f8e2f457d89b0abb39f128b4e06a6d708da5214b354e146db8'
            and digest(plan) == 'e557ba52026be304097e9eb86378f365ea4a01b4fe4b3dc6d76659be9238de45'
            and digest(pins) == '4f1c90246a78e9491fa619fc2b76f7dc67a1a68ac90988e4d3d5dedf7e0e967c',
            'different driver, plan or source pins')
    argv = [sys.executable, '-B', '-u', str(driver), '--plan', str(plan),
            '--source-pins', str(pins), '--prefix', str(native / 'opam/conleche-linux'),
            '--profile', 'agua', '--compile-only', '--keep-going']
    for folder in ('linux-generated', 'checker-byte-groups-v1', 'checker-link-segments-v3'):
        argv.extend(['--source-root', str(native / folder)])
    argv.extend(['--origin', str(prior), '--build', str(native / here.name)])
    print('Starting', json.dumps(argv), flush=True)
    with (here / 'driver.log').open('xb') as out:
        os.dup2(out.fileno(), 1)
        os.dup2(out.fileno(), 2)
    os.execv(sys.executable, argv)


if __name__ == '__main__':
    main()
