"""Capture the original live driver and kernel, or the orphan driver's Linux wait status.

Read only the two pinned processes. No waiting on or signaling process groups.
Run at the original paths with unmasked access to these procfs members.
"""
from datetime import datetime, timezone
from hashlib import sha256
import json
import os
from pathlib import Path
import shlex
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
BUILD = Path('/workspace/.proof-native') / HERE.name
ATTEMPT = BUILD / 'evidence' / '20261216T212445-c1e8c6c1365740a2b1d694b2c7d28233'
LAUNCH = HERE / 'launch-tool-return.json'
REQUEST = ATTEMPT / 'request.json'
SESSION = 11547
DRIVER, KERNEL = 376167, 376598
START = {DRIVER: 9636092, KERNEL: 9640935}
LAUNCH_SHA = '0a8947df227014ad687479c283da916036c23596e6484cfb4df3a51a29f7ca82'
REQUEST_SHA = 'f0f6ecc3cea953d3d16cfd959168aec1c9df2797d729ecad6296ce2add8a753f'


def need(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def status(pid):
    # stat fields 3, 4, 5, 6, 22 and 52 after the parenthesized process name.
    fields = (Path('/proc') / str(pid) / 'stat').read_text().rsplit(') ', 1)[1].split()
    need(int(fields[19]) == START[pid], 'PID reused')
    return dict(pid=pid, ppid=int(fields[1]), group=int(fields[2]), sid=int(fields[3]),
                start_ticks=int(fields[19]), state=fields[0], wait_status=int(fields[49]))


def inspect(pid, cwd, argv, output):
    proc = Path('/proc') / str(pid)
    first = status(pid)
    need(first['state'] in 'RSD', 'process not active')
    need(os.readlink(proc/'exe') == argv[0] and os.readlink(proc/'cwd') == str(cwd)
         and os.readlink(proc/'fd/1') == str(output), 'unverified executable, cwd or stdout')
    command = (proc / 'cmdline').read_bytes()
    need(command == b''.join(x.encode() + b'\0' for x in argv), 'command changed')
    now = status(pid)
    need(now['state'] in 'RSD' and now['ppid'] == first['ppid'], 'identity changed')
    return dict(**now, executable=argv[0], executable_sha256=digest(Path(argv[0])),
                cwd=str(cwd), stdout=str(output), command_sha256=sha256(command).hexdigest())


def capture():
    need(digest(LAUNCH) == LAUNCH_SHA and digest(REQUEST) == REQUEST_SHA, 'request mismatch')
    start, req = [json.loads(p.read_bytes()) for p in (LAUNCH, REQUEST)]
    need(start['result']['session_id'] == SESSION, 'launch ID mismatch')
    cmd = shlex.split(start['arguments']['cmd'].split('\nexec ')[1].split(' > ')[0])
    driver = inspect(DRIVER, ROOT, cmd, HERE/'driver.log')
    worker = inspect(KERNEL, BUILD, req['command'], ATTEMPT/'command.log')
    need(driver['ppid'] == 1 and worker['ppid'] == DRIVER, 'parent mismatch')
    need(worker['executable_sha256'] == req['executable']['sha256'], 'kernel executable')
    need(digest(ROOT/cmd[3]) == req['inputs'][str(BUILD/'controls/rocq_incremental.py')], 'driver')
    with (ATTEMPT/'samples.jsonl').open('rb') as stream:
        member, = json.loads(stream.readline())['members']
    need(all(worker[k] == member[k] for k in ('pid','ppid','start_ticks')), 'first sample')
    return dict(driver=driver, kernel=worker, first_member=member)


def finished():
    live = json.loads((HERE/'surviving-processes.json').read_bytes())
    item = status(DRIVER)
    need(item['state'] == 'Z' and item['ppid'] == 1, 'no retained driver exit')
    need(all(live['driver'][key] == item[key] for key in ('pid','ppid','group','sid','start_ticks')),
         'orphan identity')
    return dict(driver=item, observed_wait_code=os.waitstatus_to_exitcode(item['wait_status']),
                result_sha256=digest(BUILD/'result.json'), receipt_sha256=digest(ATTEMPT/'receipt.json'),
                log_sha256=digest(HERE/'driver.log'), live_sha256=digest(HERE/'surviving-processes.json'))


if __name__ == '__main__':
    which, = sys.argv[1:]
    observation = {'live':capture, 'exit':finished}[which]()
    print(json.dumps(dict(**observation, kind=which, utc=datetime.now(timezone.utc).isoformat(),
                          session=SESSION, terminal_tool_return_available=False,
                          launch_sha256=LAUNCH_SHA, request_sha256=REQUEST_SHA,
                          full_port_complete=False, proof_acceptance=False), indent=2))
