"""Cross-check independent status observations against this exact run."""
from datetime import datetime
from hashlib import sha256
import json
from pathlib import Path
import shlex

import orphan as snap


def check(leader, result, summary):
    here = snap.HERE
    need = snap.need
    need(not (here/'terminal-tool-return.json').exists(), 'use original terminal check')
    need(snap.digest(snap.LAUNCH) == snap.LAUNCH_SHA and
         snap.digest(snap.REQUEST) == snap.REQUEST_SHA, 'changed launch or request')
    launch = json.loads(snap.LAUNCH.read_bytes())
    request = json.loads(snap.REQUEST.read_bytes())
    items = []
    for name, kind in [('surviving-processes', 'live'), ('driver-exit', 'exit')]:
        data = (here / (name + '.json')).read_text()
        tool = json.loads((here / (name + '-tool-return.json')).read_bytes())
        need(tool['tool'] == 'exec_command' and tool['result']['exit_code'] == 0
             and tool['result']['output'] == data and tool['arguments']['cmd'] ==
             f'python3 -B verification/cloud/evidence/{here.name}/orphan.py {kind}',
             'missing independent tool observation')
        item = json.loads(data)
        need(item['kind'] == kind and item['session'] == launch['result']['session_id'] == snap.SESSION
             and item['request_sha256'] == snap.REQUEST_SHA and item['launch_sha256'] == snap.LAUNCH_SHA
             and item['terminal_tool_return_available'] is False
             and not item['proof_acceptance'] and not item['full_port_complete'], 'bad observation')
        items.append(item)
    live, done = items
    need(datetime.fromisoformat(live['utc']) < datetime.fromisoformat(done['utc']), 'order')
    runner, kernel = live['driver'], live['kernel']
    driver = shlex.split(launch['arguments']['cmd'].split('\nexec ')[1].split(' > ')[0])
    for row, pid, cwd, cmd, log in [
            (runner, snap.DRIVER, snap.ROOT, driver, here/'driver.log'),
            (kernel, snap.KERNEL, snap.BUILD, request['command'], snap.ATTEMPT/'command.log')]:
        arg_hash = sha256(b''.join(x.encode()+b'\0' for x in cmd)).hexdigest()
        need(row['pid'] == pid and row['start_ticks'] == snap.START[pid]
             and row['command_sha256'] == arg_hash and row['cwd'] == str(cwd)
             and row['stdout'] == str(log) and row['executable'] == cmd[0]
             and row['executable_sha256'] == snap.digest(Path(cmd[0])), 'live command')
    need(all(kernel[k] == leader[k] == live['first_member'][k]
             for k in ('pid','ppid','start_ticks')), 'wrong recorded kernel')
    need(kernel['ppid'] == runner['pid'] and runner['ppid'] == 1, 'wrong surviving process')
    need(all(done['driver'][k] == runner[k] for k in ('pid','ppid','group','sid','start_ticks')),
         'different driver')
    need(done['driver']['state'] == 'Z' and done['driver']['wait_status'] == 0
         and done['observed_wait_code'] == 0, 'exit status')
    for key, path in [('live', here/'surviving-processes.json'), ('result', snap.BUILD/'result.json'),
                      ('log', here/'driver.log'), ('receipt', snap.ATTEMPT/'receipt.json')]:
        need(done[key+'_sha256'] == snap.digest(path), key)
    need(summary == dict(status=result['status'], compiled=0, reused=7032, recursive_kernel_checked=True,
                         proof_acceptance=False, full_port_complete=False), 'final driver output')
    print('Lost session', snap.SESSION, 'matched to surviving driver and kernel. Linux wait status zero.')
