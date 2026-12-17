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


import re
from rocq_group_report import report, uncomment
from rocq_trailing_queries import QUERY
from rocq_joint_review import project, FLAGS

ordered = [
    "AguaLPendingRulePointers",
    "AguaLPendingRuleNested",
    "AguaLPendingRuleSum",
    "AguaLPendingRuleStored",
    "X64PresizeNumericBytes",
    "X64PresizeNumericGroups",
    "X64PresizeNumericRound",
    "X64PresizeNumericGate",
    "X64PresizeNumericWrite",
    "X64PresizeNumericReturn",
    "X64InternNumericBytes",
    "X64InternNumericSteps",
    "X64PresizeNumericFields",
    "X64DriverNumericPresize",
    "X64AlignedPresizeAssumptions"
]
direct, paired, combined = ordered[:4], ordered[4:-1], ordered[-1]
prior = 'agua-worker-pins-build-v3'
old = saved(prior)
need(digest(old) == '6a3e73606185068bf5bb982ca350f6682050234304185048c95550b4a2d25f55', 'base plan')
before = json.loads(old)
targets = before['targets'] + direct + [paired[-1], combined]
trial, info = compare(old, targets)
graph = json.loads(trial[0])
modules = graph['modules']
need(all(modules[n] == row for n, row in before['modules'].items())
     and graph['order'][:len(before['order'])] == before['order']
     and len(before['targets']) == 59 and len(targets) == 65, 'changed predecessor')
need(modules.keys() - before['modules'].keys() == set(ordered), 'unexpected dependencies')
raw = {n:Path(modules[n]['path']).read_bytes() for n in ordered}
groups = {}
for n in direct + paired:
    source = uncomment(raw[n].decode())
    proofs = re.findall(r'^(?:Theorem|Lemma|Corollary) (\w+)', source, re.M)
    local = re.findall(r'^Local (?:Theorem|Lemma|Corollary) (\w+)', source, re.M)
    need(proofs and len(proofs) == len(set(proofs)) and
         len(proofs) + len(local) == source.count('Qed.'), n)
    need(not re.search(r'\b(?:admit|Admitted|Axioms?|Abort|Parameters?|Hypotheses|Hypothesis|native_cast_no_check|vm_cast_no_check|exact_no_check)\b',source), n)
    groups[n] = ['ConLeche.'+n+'.'+n+'.'+p for p in proofs]
    if n in direct:
        matched, = QUERY.finditer(raw[n])
        need(matched[1].decode().split() == groups[n] and matched.end() == len(raw[n]) and
             raw[n].count(b'Print Assumptions') == 1, 'direct queries')
    else:
        need(b'Print Assumptions' not in raw[n], 'unexpected extra query')
need(sum(len(groups[n]) for n in direct) == 37 and sum(len(groups[n]) for n in paired) == 73, 'group sizes')
queries = {k:groups[k] for k in paired}
need(report(queries) == raw[combined], 'report content')
manifest = dict(report=combined, report_sha256=digest(raw[combined]), files=len(paired),
                names=73, queries=queries, **FLAGS)
delta = encode(pack(shared, *trial))
for path, data in [('delta.json',delta), ('queries.json',(json.dumps(manifest, indent=2)+'\n').encode())]:
    if sys.argv[1:] == ['--stage']:
        with (here/path).open('xb') as out:
            out.write(data)
    need((here/path).read_bytes() == data,'changed plan or manifest')
origins = ['agua-worker-call-audit-v1','agua-worker-nstr-entry-v5','x64-rom-eq-return-v3']
earlier = project(origins + [prior])
joint = project(origins + [here.name])
need(earlier.info['closure_sha256'] == '2f86322c7e4973370557cbe46b6d3cbc7d7423a3308b04eecf1fb81f994f624b'
     and all(joint.plan['modules'][n] == r for n,r in earlier.plan['modules'].items())
     and joint.plan['targets'][:174] == earlier.plan['targets']
     and joint.plan['order'][:7649] == earlier.plan['order'], 'earlier kernel selection changed')
info.update(groups=groups, new_queries=sum(map(len,groups.values())),
            joint={key:joint.info[key] for key in ['modules','targets','imports','kernel_inputs','closure_sha256']},
            **FLAGS)
print(json.dumps(info,indent=2))
