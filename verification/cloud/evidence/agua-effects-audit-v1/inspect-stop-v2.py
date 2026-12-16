"""Recheck the refused admission. An absent kernel process gives no proof credit."""
from pathlib import Path
import json
import runpy

here = Path(__file__).resolve().parent
launch = runpy.run_path(str(here / 'inspect-start.py'))
from rocq_incremental import need, sha

build = launch['build']
request = launch['request']
attempt = launch['request_file'].parent


def read(p):
    return json.loads(p.read_bytes())


result = read(build / 'result.json')
need(result['status'] == 'failed' and not result['compile_only'], 'status')
need(not result['failed_modules'] and not result['blocked_modules'] and not result['compiled_modules']
     and sorted(result['reused_modules']) == sorted(launch['order']), 'reuse')
need(len(result['commands']) == 6, 'commands')
for command in result['commands']:
    path = Path(command['receipt'])
    need(path.parent.parent == build / 'evidence' and sha(path) == command['receipt_sha256'], 'receipt')
    receipt = read(path)
    for name, digest in receipt['evidence_files'].items():
        need(Path(name).name == name and sha(path.with_name(name)) == digest, name)
    if path.parent != attempt:
        need(receipt['status'] == 'command_passed_not_proof_accepted' and receipt['exit_code'] == 0, 'probe')
need(path.parent == attempt and receipt['status'] == 'admission_refused', 'last receipt')
need(receipt['exit_code'] is None and 'leader' not in receipt, 'unexpected process')
need(receipt['failure'] == 'RuntimeError: insufficient measured headroom for cap plus reserve', 'reason')
need(set(receipt['evidence_files']) == {'request.json','admission.json'}, 'evidence')
need(request['status'] == 'not_started' and request['failure'] is None, 'initial state')
need({k: receipt[k] for k in request} == dict(request, status='admission_refused',
     failure=receipt['failure']), 'request')
need(not any((attempt / n).exists() for n in ('command.log','samples.jsonl')), 'observed run')
for doc in (receipt,result):
    need(not doc['proof_acceptance'] and not doc['full_port_complete'], 'flags')
need(not result['recursive_kernel_checked'] and not result['partial_certificate_issued'], 'certificate')
terminal = read(here / 'terminal-tool-return.json')
started = read(here / 'launch-tool-return.json')
need(terminal['arguments']['session_id'] == started['result']['session_id']
     and terminal['result']['exit_code'] == 1, 'terminal mismatch')
required = receipt['policy']['reserve_bytes'] + receipt['policy']['rss_cap_bytes']
available = read(attempt / 'admission.json')['effective_headroom_bytes']
need(available < required and required == 21 * 2**30, 'headroom')
print('Verified', len(result['commands']), 'receipts including', sha(path))
print('Required', required, 'available', available, 'short', required - available)
print('No kernel process. recursive_kernel_checked=false full_port_complete=false')
