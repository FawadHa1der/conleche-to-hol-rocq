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


from rocq_group_report import report, uncomment
import re

trial = saved('agua-worker-name-audit-v1')
old = json.loads(trial)
rocq = cloud.parents[1] / 'rocq'
query = json.loads((here / 'queries.json').read_text())
targets = ["AguaLPendingTempListHandoff","AguaLPendingTempListTyped","AguaLPendingTempListAfterRemaining","AguaLPendingTempListAfterStoreCases","AguaLPendingTempListAfterRom","AguaLPendingTempListAfterReserved","AguaLPendingTempListAfterLevelGet","AguaLPendingTempListAfterParsed","AguaLPendingTempListAfterDivision","AguaLPendingTempListAfterPiJoin","AguaLPendingTempListPiLeaves","AguaLPendingTempListAfterFrontierStores","AguaLPendingTempListAfterPublished","AguaLPendingTempListPiRows","AguaLPendingTempListPiResolved","AguaLPendingTempListPiGeometry","AguaLPendingTempListScratchFresh","AguaLPendingTempListScratchRows","AguaLPendingTempListScratchResolved","AguaLPendingMemoStartResolved","AguaLPendingParamStartResolved","AguaLPendingParamNamesResolved","AguaLWorkerNamesAssumptions","AguaLPendingRuleStartResolved","AguaLRuleStartAssumptions"]
names = ["AguaLPendingRuleStartVisit","AguaLPendingRuleStartFill","AguaLPendingRuleStartRom","AguaLPendingRuleStartIw","AguaLPendingRuleStartPromote","AguaLPendingRuleStartSlice","AguaLPendingRuleStartPath","AguaLPendingRuleStartLow","AguaLPendingRuleStartTier","AguaLPendingRuleStartHighCells","AguaLPendingRuleStartLists","AguaLPendingRuleStartView","AguaLPendingRuleStartAux","AguaLPendingRuleStartStored","AguaLPendingRuleStartHistory","AguaLPendingRuleStartResolved"]
need(query['files'] == len(names) and list(query['queries']) == names
     and query['names'] == 89 and query['report'] == targets[-1]
     and old['targets'] == targets[:-2], 'wrong source or target set')
proofs = 0
for n in names:
    src = uncomment((rocq / (n + '.v')).read_text())
    need(src.strip().endswith('End ' + n + '.') and src.count('Proof.') == src.count('Qed.'), n)
    proofs += src.count('Proof.')
    public = re.findall(r'^(?:Lemma|Theorem|Corollary) (\w+)', src, re.M)
    local = re.findall(r'^Local (?:Lemma|Theorem|Corollary) (\w+)', src, re.M)
    need(len(public) + len(local) == src.count('Proof.'), 'unclassified proof ' + n)
    need(['ConLeche.' + n + '.' + n + '.' + key for key in public] == query['queries'][n],
         'incomplete report ' + n)
data = report(query['queries'])
need(proofs == 89 and sum(map(len, query['queries'].values())) == 89 and
     data == (rocq / (targets[-1] + '.v')).read_bytes()
     and digest(data) == query['report_sha256'], 'wrong theorem inventory')
sources, summary = compare(trial, targets)
modules = json.loads(sources[0])['modules']
origin = json.loads(saved('agua-worker-list-stores-v2'))['modules']
need(all(modules[n] == row for n, row in origin.items()) and
     all(modules[n] == row for n, row in old['modules'].items()) and
     modules.keys() - old['modules'].keys() == set(names + [targets[-1]]), 'changed closure')
if sys.argv[1:] == ['--save']:
    with (here / 'delta.json').open('xb') as stream:
        stream.write(encode(pack(shared, *sources)))
need(unpack(shared, json.loads((here/'delta.json').read_bytes())) == sources, 'changed plan or pins')
summary.update(compiler_plan=len(origin), new_sources=sorted(modules.keys()-origin.keys()),
               prior_sources=len(old['modules']), added_sources=names + [targets[-1]],
               queries=query['names'], proof_blocks=proofs, proof_acceptance=False, full_port_complete=False)
print(json.dumps(summary, indent=2, sort_keys=True))
