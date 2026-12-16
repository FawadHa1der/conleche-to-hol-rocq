"""Match the completed recursive check to its launch and original compiles."""
import json
from pathlib import Path
import re
import runpy

here = Path(__file__).resolve().parent
launch = runpy.run_path(str(here / 'inspect-start.py'))
from rocq_incremental import fresh, need, sha

build = launch['build']
request_path = launch['request_file']
attempt = request_path.parent
request = launch['request']
order = launch['order']


def starts(log):
    return re.findall(rb'^Checking library: ConLeche\.([A-Za-z0-9_]+)$', log, re.M)


def identity(record):
    return record['pid'], record['ppid'], record['start_ticks']


log = (attempt / 'command.log').read_bytes()
for prior, count in [('x64-linked-checker-v1', 569), ('x64-main-call-v2', 423),
                     ('agua-source-pending-v4', 1040), ('agua-source-aborts-v2', 395)]:
    entries = json.loads((here.parent / prior / 'plan.json').read_bytes())['modules']
    need(len(entries) == count and all(launch['entries'][k] == v for k, v in entries.items()),
         'different prior entries ' + prior)
    print(prior, count, 'unchanged project module entries')

result = json.loads((build / 'result.json').read_bytes())
need(result['status'] == 'recursive_kernel_checked_not_correspondence_accepted'
     and result['recursive_kernel_checked'] is True and result['compile_only'] is False
     and result['partial_certificate_issued'] is False, 'incomplete result')
need(not result['failed_modules'] and not result['blocked_modules'] and not result['compiled_modules']
     and sorted(result['reused_modules']) == sorted(order), 'incomplete reuse')
ref = result['kernel_receipt']
need(len(result['commands']) == 6 and ref == result['commands'][-1]
     and ref['receipt'] == str(attempt / 'receipt.json'), 'wrong kernel reference')
verified = fresh.checked_receipt(ref, request['command'], build, map(Path, request['inputs']),
                                 [], request['executable']['sha256'])
need(verified == attempt, 'wrong kernel execution')
receipt = json.loads((attempt / 'receipt.json').read_bytes())
for doc in (result, receipt):
    need(doc['full_port_complete'] is False and doc['proof_acceptance'] is False, 'flags')
if (here / 'terminal-tool-return.json').exists():
    terminal = json.loads((here / 'terminal-tool-return.json').read_bytes())
    started = json.loads((here / 'launch-tool-return.json').read_bytes())
    need(terminal['result']['exit_code'] == 0 and
         terminal['arguments']['session_id'] == started['result']['session_id'], 'terminal mismatch')
else:
    from check_orphan import check
    check(receipt['leader'], result, json.loads((here/'driver.log').read_text().splitlines()[-1]))
expected = identity(receipt['leader'])
elapsed = -1
peak = 0
with (attempt / 'samples.jsonl').open('rb') as stream:
    for count, line in enumerate(stream, 1):
        sample = json.loads(line)
        need(elapsed < sample['elapsed_seconds'], 'sample order')
        elapsed = sample['elapsed_seconds']
        need([identity(r) for r in sample['members']] == [expected], 'kernel identity')
        peak = max(peak, sum(r['rss_bytes'] for r in sample['members']))
need(receipt['elapsed_seconds'] >= elapsed and receipt['sampled_peak_group_rss_bytes'] == peak, 'samples')
print(count, 'samples, peak group RSS', peak, 'bytes')
need(set(receipt['evidence_files']) == {'admission.json', 'command.log', 'final-memory.json',
                                       'request.json', 'samples.jsonl'}, 'incomplete kernel evidence')
need(all(receipt[k] == v for k, v in request.items() if k not in ('status', 'exit_code')),
     'kernel launch changed')
libraries = [name.decode() for name in starts(log)]
need(sorted(libraries) == sorted(order), 'missing, duplicate or unplanned library')
need(fresh.kernel_summary(log.decode()) == result['assumption_categories'], 'assumption categories')
print('Kernel result', sha(build / 'result.json'))
print('Kernel receipt', sha(attempt / 'receipt.json'))
print('All', len(libraries), 'project libraries reached exactly once')
print(result['assumption_categories'])
print('full_port_complete=false')
