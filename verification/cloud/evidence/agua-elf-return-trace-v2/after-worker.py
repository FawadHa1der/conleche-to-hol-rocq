"""Wait for this exact compiler driver, then run one independent kernel audit."""
import hashlib
import json
import os
from pathlib import Path
import select
import sys

here = Path(__file__).resolve().parent
root = here.parents[3]
native = root.parent / '.proof-native'
worker = native / 'main-stop-install-drain-v1'
origin = native / 'agua-elf-return-trace-v1'
driver = root / 'verification/cloud/rocq_incremental.py'


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def require(condition, detail):
    if not condition:
        raise RuntimeError(detail)


def launch():
    require(Path.cwd() == root and not (native / here.name).exists(), 'source or destination')
    require(digest(worker / 'identity.json') == 'be2248917c329ce043374843cc325d4536e3a11fa452af6af179007175ef00ed',
            'worker selection changed')
    pid = 79060
    proc = Path('/proc') / str(pid)
    if not (worker / 'result.json').is_file():
        fd = os.pidfd_open(pid)
        try:
            fields = (proc / 'stat').read_text().rsplit(')', 1)[1].split()
            argv = (proc / 'cmdline').read_bytes().decode().rstrip('\0').split('\0')
            require(int(fields[19]) == 2904114 and argv[-2:] == ['--build', str(worker)]
                    and Path(argv[3]).resolve(strict=True) == driver, 'different live worker')
            print('Waiting for worker driver', pid, fields[19], flush=True)
            poller = select.poll()
            poller.register(fd, select.POLLIN)
            poller.poll()
        finally:
            os.close(fd)
    result = json.loads((worker / 'result.json').read_bytes())
    require(result['status'] in ('compiled_diagnostic_not_kernel_checked', 'failed')
            and result['compile_only'] is True and result['proof_acceptance'] is False
            and result['full_port_complete'] is False, 'unexpected worker result')
    print('Worker result', result['status'], digest(worker / 'result.json'), flush=True)
    require(digest(origin / 'identity.json') == 'b0d0271957be568e3f9778a2290257686779715c1c91616b417dd64d6403e122',
            'different compiler origin')
    helpers = json.loads((worker / 'identity.json').read_bytes())['helpers']
    require(all(digest(Path(name)) == expected for name, expected in helpers.items()), 'driver changed')
    sys.path.insert(0, str(driver.parent))
    from rocq_incremental import validate_plan, validate_profile, policies
    from linux_job import memory_sample
    profile = 'agua-return'
    inputs = here / 'inputs'
    files = [inputs / name for name in ('plan.json', 'pins.json')]
    for f in files:
        require(f.read_bytes() == (origin / ('source-' + f.name)).read_bytes(), 'different input ' + f.name)
    order, entries, targets = validate_plan(*(json.loads(f.read_bytes()) for f in files))
    validate_profile(profile, entries, targets)
    require(all(digest(root / row['path']) == row['sha256'] for row in entries.values()), 'source changed')
    policy = policies(profile)
    free = memory_sample()['effective_headroom_bytes']
    print('Audit admission check', len(order), len(targets), free, flush=True)
    require(free >= policy['rss_cap_bytes'] + policy['reserve_bytes'], 'insufficient headroom')
    args = [sys.executable, '-B', '-u', str(driver), '--plan', str(files[0]), '--source-pins', str(files[1]),
            '--prefix', str(native / 'opam/conleche-linux'), '--profile', profile]
    for directory in ('linux-generated', 'checker-byte-groups-v1', 'checker-link-segments-v3'):
        args.extend(['--source-root', str(native / directory)])
    args.extend(['--origin', str(origin), '--build', str(native / here.name)])
    print('Launching', json.dumps(args), flush=True)
    os.execv(sys.executable, args)


if __name__ == '__main__':
    launch()
