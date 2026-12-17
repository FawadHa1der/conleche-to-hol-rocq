"""Compare the target planner and full planner on saved source selections."""
from pathlib import Path
import json
import sys
import time

here = Path(__file__).resolve().parent
cloud = here.parents[1]
sys.path.insert(0, str(cloud))
from rocq_dependencies import plan
from rocq_fixed_retry import replan
from rocq_incremental import need
from rocq_plan_delta import digest, encode, pack, unpack

native = Path('/workspace/.proof-native')
roots = [here.parent / 'name-promotion-control-f7-independent-source-v2/generated-source-snapshots',
         native / 'linux-generated', native / 'checker-byte-groups-v1', native / 'checker-link-segments-v3']
base = (here.parent / 'agua-elf-request-rows-v1/plan.json').read_bytes()
shared, _ = unpack(base, json.loads((here.parent / 'agua-output-report-v1/delta.json').read_bytes()))


def saved(name):
    raw, _ = unpack(shared, json.loads((here.parent / name / 'delta.json').read_bytes()))
    return raw


def compare(old, targets):
    started = time.monotonic()
    new, pins = replan(old, digest(old), [], extra_roots=roots, targets=targets)
    middle = time.monotonic()
    full = plan(targets, extra_roots=roots)
    want = encode(full), encode({n: row['sha256'] for n, row in full['modules'].items()})
    end = time.monotonic()
    need((new, pins) == want, 'new planner differs from full traversal')
    return (new, pins), dict(roots=targets, source_hashes=full['module_count'],
                             imports=sum(len(row['imports']) for row in full['modules'].values()),
                             full_seconds=round(end-middle, 4), retry_seconds=round(middle-started, 4),
                             matched_plan_sha256=digest(new), matched_pins_sha256=digest(pins))


import rocq_group_report as group
import re

trial = saved('agua-worker-scratch-report-v1')
old = json.loads(trial)
targets = ["AguaLPendingTempListHandoff","AguaLPendingTempListTyped","AguaLPendingTempListAfterRemaining","AguaLPendingTempListAfterStoreCases","AguaLPendingTempListAfterRom","AguaLPendingTempListAfterReserved","AguaLPendingTempListAfterLevelGet","AguaLPendingTempListAfterParsed","AguaLPendingTempListAfterDivision","AguaLPendingTempListAfterPiJoin","AguaLListWorkerAssumptions","AguaLPendingTempListPiLeaves","AguaLPendingTempListAfterFrontierStores","AguaLPendingTempListAfterPublished","AguaLListPublicationAssumptions","AguaLPendingTempListPiRows","AguaLPendingTempListPiResolved","AguaLPendingTempListPiGeometry","AguaLPendingTempListScratchFresh","AguaLPendingTempListScratchRows","AguaLListScratchAssumptions","AguaLPendingTempListScratchResolved","AguaLListWriteAssumptions"]
names = ["AguaLPendingTempListPiPosition","AguaLPendingTempListScratchPosition","AguaLPendingTempListScratchLoops","AguaLPendingTempListScratchBounds","AguaLPendingTempListScratchPointwise","AguaLPendingTempListScratchShift","AguaLPendingTempListScratchClock","AguaLPendingTempListScratchMultiply","AguaLPendingTempListScratchQuotient","AguaLPendingTempListScratchDivide","AguaLPendingTempListScratchDivArgs","AguaLPendingTempListScratchDivCalls","AguaLPendingTempListScratchArithmetic","AguaLPendingTempListScratchDigits","AguaLPendingTempListScratchStores","AguaLPendingTempListScratchResolved"]
rocq = cloud.parents[1]/'rocq'
originals = json.loads((here/'originals.json').read_bytes())
submitted = json.loads((here/'submitted-queries.json').read_bytes())
original_report = (here/'submitted-report.v').read_bytes()
need(original_report == group.report(submitted['queries'])
     and submitted['report_sha256'] == digest(original_report)
     and list(submitted['queries']) == names and submitted['files'] == len(names)
     and submitted['names'] == 80 and submitted['report'] == targets[-1],
     'changed original group')
need(list(originals)==names and old['targets']==targets[:-2], 'scope')
queries = {}
count = proofs = 0
for n in names:
    body = (rocq/(n+'.v')).read_bytes()
    original = body
    if n == 'AguaLPendingTempListScratchArithmetic':
        lines = body.splitlines(keepends=True)
        need(lines[14].endswith(b'AguaLPendingTempListScratchShift\n'), 'wrong import line')
        lines[14] = lines[14][:-1] + b' \n'
        original = b''.join(lines)
    text = original + originals[n]['original_query'].encode()
    prefix, before = group.split_query(n, text)
    need(before == submitted['queries'][n], 'unknown original query')
    need(prefix == original and digest(text)==originals[n]['sha256'], 'changed draft ' + n)
    count += len(before)
    src = group.uncomment(body.decode())
    need(src.count('Proof.')==src.count('Qed.'), 'unbalanced proof blocks')
    proofs += src.count('Proof.')
    public = re.findall(r'^(?:Lemma|Theorem|Corollary) (\w+)',src,re.M)
    names_now = ['ConLeche.' + n + '.' + n + '.' + key for key in public]
    need(set(before) <= set(names_now), 'removed query in ' + n)
    queries[n] = names_now
data = group.report(queries)
query = dict(report=targets[-1], report_sha256=digest(data), files=len(names),
             names=sum(map(len, queries.values())), queries=queries, proof_acceptance=False, full_port_complete=False)
need(count==80 and query['names']==96, 'check theorem inventory ' + str(query['names']))
if sys.argv[1:] == ['--save']:
    with (here/'queries.json').open('x') as out:
        out.write(json.dumps(query, indent=2)+'\n')
    with (rocq/(targets[-1]+'.v')).open('xb') as out:
        out.write(data)
need((here/'queries.json').read_text() == json.dumps(query, indent=2)+'\n'
     and (rocq/(targets[-1]+'.v')).read_bytes()==data, 'wrong grouped report')
sources, summary = compare(trial, targets)
modules = json.loads(sources[0])['modules']
origin = json.loads(saved('agua-worker-list-stores-v2'))['modules']
need(all(modules[k] == v for k,v in old['modules'].items())
     and modules.keys()-old['modules'].keys()==set(names + [targets[-1]]),
     'source change or extra modules ' + str(modules.keys()-old['modules'].keys()-set(names+[targets[-1]])))
need(all(modules[k] == v for k,v in origin.items()), 'compiler candidates changed')
if sys.argv[1:] == ['--save']:
    with (here/'delta.json').open('xb') as out:
        out.write(encode(pack(shared, *sources)))
need(unpack(shared, json.loads((here/'delta.json').read_bytes())) == sources, 'changed plan or pins')
summary.update(prior_sources=len(old['modules']), added_sources=names + [targets[-1]],
               compiler_plan=len(origin), new_sources=sorted(modules.keys()-origin.keys()),
               original_queries=count, queries=query['names'], proof_blocks=proofs,
               proof_acceptance=False, full_port_complete=False)
print(json.dumps(summary, indent=2, sort_keys=True))
