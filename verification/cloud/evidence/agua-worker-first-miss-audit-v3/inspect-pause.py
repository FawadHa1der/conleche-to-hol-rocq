"""Validate a joint audit interrupted at the user’s request."""
from pathlib import Path
import hashlib
import shlex
import json
import re
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parents[1]))
import rocq_joint_review as joint
from rocq_incremental import need, sha

pin = '1caf996fa467726b1babea12eeb417b952a14425470bd597c3557b4e8e438403'
joint.review('--start', here.name, pin)
spec = joint.pinned((here / 'origins.json').read_bytes(), pin)
exit_info = joint.driver_exit.verify(spec['argv'])
need(exit_info['exit_code'] == 1 and exit_info['wait_status'] == 256
     and exit_info['signal'] is None, 'driver wait')
build = joint.BASE / here.name
attempt = build / 'evidence' / '20261217T213239-2b80603d35bb4777988d7bdca9219a8f'
need(sha(attempt / 'request.json') == '4cbf1fc59c69b5f0443c05b871c64d1133366fdc1b3678c407aaeea895082982', 'wrong attempt')
order = joint.read(build / 'source-plan.json')['order']
request = joint.read(attempt / 'request.json')
r = json.loads((attempt / 'receipt.json').read_bytes())
result = json.loads((build / 'result.json').read_bytes())
need(not (here / 'terminal-tool-return.json').exists(), 'original tool session lost')
need(sha(here / 'pause.log') == 'af7b5d7c75cac367bc9ceb2aea3afed8ce9a6800ea405773a36c8e0dbee68cfe', 'pause')
need(sha(attempt / 'receipt.json') == 'd4449a30041e3ce0dcfe846a583ab2b9734f38fd3133798dc36a361b780ec48e', 'receipt')
seen, action = (here / 'pause.log').read_text().splitlines()
live = json.loads(seen)
need(action == 'Requested SIGTERM only for the pinned checker via pidfd'
     and live['intent'] == 'user pause' and live['recursive_kernel_checked'] is False
     and r['started_utc'] < live['observed_utc'] <= r['finished_utc'] <= exit_info['observed_utc'], 'order')
launch = joint.read(here / 'launch-tool-return.json')
need(launch['result']['session_id'] == 6919, 'launch session')
cmds = [shlex.split(launch['arguments']['cmd'])[1:], spec['argv'], request['command']]
m, d, c = live['processes']
for row, argv in zip((m, d, c), cmds, strict=True):
    raw = b''.join(a.encode() + b'\x00' for a in argv)
    need(hashlib.sha256(raw).hexdigest() == row['cmdline_sha256'], 'cmdline')
need(m['pid'] == exit_info['monitor_pid'] == d['parent'] and m['parent'] == 1
     and d['pid'] == exit_info['driver_pid'] == c['parent'] == r['leader']['ppid']
     and c['pid'] == c['group'] == r['leader']['pid'] == r['leader']['pgrp']
     and c['start_ticks'] == r['leader']['start_ticks'], 'process identity')
need(request['failure'] is None and request['status'] == 'not_started' and request['exit_code'] is None,
     'initial request')
need(all(r[k] == v for k, v in request.items() if k not in ('status', 'exit_code', 'failure')), 'launch')
need(result['status'] == 'failed' and result['recursive_kernel_checked'] is False
     and not result['partial_certificate_issued'] and not result['compiled_modules']
     and sorted(result['reused_modules']) == sorted(order), 'driver')
need(r['status'] == 'command_failed' and r['exit_code'] == -15
     and r['failure'] == 'RuntimeError: nonzero command exit' and 'stop_action' not in r,
     'checker termination')
for doc in (r, result):
    need(doc['proof_acceptance'] is False and doc['full_port_complete'] is False, 'flags')
need(set(r['evidence_files']) == {'admission.json', 'command.log',
                                  'request.json', 'samples.jsonl'}, 'incomplete kernel evidence')
for name, digest in r['evidence_files'].items():
    need(sha(attempt / name) == digest, name)
peak, low, elapsed = 0, 1 << 64, -1
policy = r['policy']
with (attempt / 'samples.jsonl').open('rb') as stream:
    for count, line in enumerate(stream, 1):
        sample = json.loads(line)
        need(elapsed < sample['elapsed_seconds'] and low >= policy['reserve_bytes'], 'sample order')
        elapsed = sample['elapsed_seconds']
        member, = sample['members']
        need(all(member[k] == r['leader'][k] for k in ('pid', 'ppid', 'pgrp', 'start_ticks')), 'identity')
        peak = max(peak, member['rss_bytes'])
        low = min(low, sample['memory']['effective_headroom_bytes'])
need(r['sampled_peak_group_rss_bytes'] == peak <= policy['rss_cap_bytes'], 'RSS')
need(r['minimum_headroom_bytes'] == low >= policy['reserve_bytes'], 'headroom')
log = (attempt / 'command.log').read_bytes()
starts = re.findall(rb'^Checking library: ConLeche\.([A-Za-z0-9_]+)$', log, re.M)
need(len(starts) == len(set(starts)) and {k.decode() for k in starts} < set(order)
     and b'CONTEXT SUMMARY' not in log, 'kernel status')
print(len(starts), 'started through', starts[-1].decode(), count, 'samples', r['elapsed_seconds'], 's')
print('Peak RSS', peak, 'headroom', low, 'reserve', policy['reserve_bytes'])
print('Kernel receipt', sha(attempt / 'receipt.json'))
print('Result', sha(build / 'result.json'))
print('user_pause recursive_kernel_checked=false full_port_complete=false')
