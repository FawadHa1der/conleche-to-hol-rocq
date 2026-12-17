"""Validate a joint audit stopped by the live memory guard."""
from pathlib import Path
import json
import re
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parents[1]))
import rocq_joint_review as joint
from rocq_incremental import need, sha

pin = '5d2045f47baf2387c5e13abe2ada7d85414ac4b9966f3ca038215c9fb9c9d954'
joint.review('--start', here.name, pin)
spec = joint.pinned((here / 'origins.json').read_bytes(), pin)
exit_info = joint.driver_exit.verify(spec['argv'])
need(exit_info['exit_code'] == 1 and exit_info['wait_status'] == 256
     and exit_info['signal'] is None, 'driver wait')
build = joint.BASE / here.name
attempt = build / 'evidence' / '20261217T204108-9138c017da044b798263e7c357c2ef27'
need(sha(attempt / 'request.json') == '535c71900a4e6cbdb783c6516131c83e3e199bdf8de00755702af65b222befe0', 'wrong attempt')
order = joint.read(build / 'source-plan.json')['order']
request = joint.read(attempt / 'request.json')
r = json.loads((attempt / 'receipt.json').read_bytes())
result = json.loads((build / 'result.json').read_bytes())
terminal = json.loads((here / 'terminal-tool-return.json').read_bytes())
started = json.loads((here / 'launch-tool-return.json').read_bytes())
need(terminal['result']['exit_code'] == 1 and
     terminal['arguments']['session_id'] == started['result']['session_id'], 'terminal mismatch')
need(request['failure'] is None and request['status'] == 'not_started' and request['exit_code'] is None,
     'initial request')
need(all(r[k] == v for k, v in request.items() if k not in ('status', 'exit_code', 'failure')), 'launch')
need(result['status'] == 'failed' and result['recursive_kernel_checked'] is False
     and not result['partial_certificate_issued'] and not result['compiled_modules']
     and sorted(result['reused_modules']) == sorted(order), 'driver')
need(r['status'] == 'resource_stopped' and r['exit_code'] == -15 and
     r['failure'] == 'RuntimeError: live memory reserve', 'stop')
need(r['stop_action'] == [dict(pid=r['leader']['pid'], signal=15,
                              start_ticks=r['leader']['start_ticks'])], 'wrong process')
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
need(r['minimum_headroom_bytes'] == low < policy['reserve_bytes'], 'headroom')
log = (attempt / 'command.log').read_bytes()
starts = re.findall(rb'^Checking library: ConLeche\.([A-Za-z0-9_]+)$', log, re.M)
need(len(starts) == len(set(starts)) and {k.decode() for k in starts} < set(order)
     and b'CONTEXT SUMMARY' not in log, 'kernel status')
print(len(starts), 'started through', starts[-1].decode(), count, 'samples', r['elapsed_seconds'], 's')
print('Peak RSS', peak, 'headroom', low, 'reserve', policy['reserve_bytes'])
print('Kernel receipt', sha(attempt / 'receipt.json'))
print('Result', sha(build / 'result.json'))
print('resource_stopped recursive_kernel_checked=false full_port_complete=false')
