"""Match the completed recursive check to its launch and reconnect records."""
import hashlib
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


def note(key):
    line, = [s for s in (here / 'reconnect.log').read_text().splitlines() if s.startswith(key + ' ')]
    return line[len(key) + 1:]


def starts(log):
    return re.findall(rb'^Checking library: ConLeche\.([A-Za-z0-9_]+)$', log, re.M)


def identity(record):
    return record['pid'], record['ppid'], record['start_ticks']


need(sha(request_path) == note('kernel request SHA-256'), 'different request')
pid, comm, parent, ticks = note('kernel pid, comm, ppid, start_ticks').split()
expected = (int(pid), int(parent), int(ticks))
need(comm == '(coqchk)' and parent == note('driver pid, comm, ppid, start_ticks').split()[0], 'parent')
sample_digest = note('sample line SHA-256')
sample_count = hits = 0
elapsed = -1
with (attempt / 'samples.jsonl').open('rb') as stream:
    for line in stream:
        sample = json.loads(line)
        sample_count += 1
        need(elapsed < sample['elapsed_seconds'], 'sample order')
        elapsed = sample['elapsed_seconds']
        if hashlib.sha256(line).hexdigest() == sample_digest:
            hits += 1
            need(elapsed == float(note('sample seconds')) and
                 [identity(r) for r in sample['members']] == [expected], 'reconnected process')
need(hits == 1, 'missing or duplicate reconnect observation')
log = (attempt / 'command.log').read_bytes()
prefix = log[:int(note('log prefix bytes'))]
need(hashlib.sha256(prefix).hexdigest() == note('log prefix SHA-256'), 'log prefix changed')
before = starts(prefix)
need(str(len(before)) + ' ' + before[-1].decode() == note('project libraries reached'), 'prefix count')
print('Reconnected kernel matched at', len(before), 'project library starts,', sample_count, 'samples in total')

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
need(identity(receipt['leader']) == expected and receipt['elapsed_seconds'] >= elapsed, 'kernel identity')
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
