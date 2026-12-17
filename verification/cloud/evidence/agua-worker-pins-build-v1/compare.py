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
from rocq_trailing_queries import QUERY
from rocq_joint_review import project, FLAGS
import re

direct = ['AguaLPendingRuleCopies', 'AguaLPendingRuleBanks']
paired = ['X64PinNumericBytes', 'X64PinNumericStart', 'X64PinNumericLoop', 'X64DriverNumericPins']
combined = 'X64AlignedPinsAssumptions'
old = saved('agua-worker-capacity-build-v1')
need(digest(old) == '0f33098a1a0d99b55969815bf1012787f36c5f2318af80c075eccdad91adcfd6', 'base plan')
before = json.loads(old)
targets = before['targets'] + direct + [paired[-1], combined]
trial, info = compare(old, targets)
graph = json.loads(trial[0])
modules = graph['modules']
added = direct + paired + [combined]
need(all(modules[n] == row for n, row in before['modules'].items())
     and graph['order'][:len(before['order'])] == before['order']
     and len(before['targets']) == 55 and modules.keys() - before['modules'].keys() == set(added),
     'unexpected extra dependencies or source change')
raw = {n:Path(modules[n]['path']).read_bytes() for n in added}
groups = {}
for n, size in zip(direct + paired, (25, 23, 31, 4, 10, 7), strict=True):
    source = uncomment(raw[n].decode())
    proofs = re.findall(r'^(?:Lemma|Theorem|Corollary) (\w+)', source, re.M)
    local = re.findall(r'^Local (?:Lemma|Theorem|Corollary) (\w+)', source, re.M)
    need(size == len(set(proofs)) == len(proofs) and
         size + len(local) == source.count('Qed.') == source.count('Proof.'), n)
    need(not re.search(r'\b(?:admit|Admitted|Axiom|Axioms|Abort|Parameter|Hypothesis|native_cast_no_check|vm_cast_no_check)\b',source), n)
    groups[n] = ['ConLeche.'+n+'.'+n+'.'+p for p in proofs]
    if n in direct:
        matched, = QUERY.finditer(raw[n])
        need(matched[1].decode().split() == groups[n] and matched.end() == len(raw[n]), 'direct queries')
    else:
        need(b'Print Assumptions' not in raw[n], 'unexpected extra query')
manifest = json.loads((here/'queries.json').read_bytes())
need({k:groups[k] for k in paired} == manifest['queries'] and manifest['report'] == combined and
     report(manifest['queries']) == raw[combined] and digest(raw[combined]) == manifest['report_sha256'],
     'report query mismatch')


def entry(module, theorem):
    text = uncomment(Path(modules[module]['path']).read_text())
    return text.split('Theorem ' + theorem + ' ')[1].split('exists bound,')[0].split()


need(entry('X64DriverNumericCapacity', 'mapped_capacity') == entry(paired[-1], 'mapped_pins'), 'entry premises')
prior, _ = unpack(shared, json.loads((here/'initial/delta.json').read_bytes()))
initial = json.loads(prior)
for name in direct + paired:
    frozen = here/'initial'/(name+'.v.txt')
    if frozen.exists():
        previous_bytes = frozen.read_bytes()
        need(digest(previous_bytes) == initial['modules'][name]['sha256'], 'original hash')
        strip = lambda data: re.sub(rb'Proof\..*?Qed\.', b'', data, flags=re.S)
        need(strip(raw[name]) == strip(previous_bytes), 'statement or specification changed')
        initial['modules'][name]['sha256'] = digest(raw[name])
need(initial == graph, 'other graph changes')
delta = encode(pack(shared, *trial))
if sys.argv[1:] == ['--stage']:
    with (here/'delta.json').open('xb') as out:
        out.write(delta)
need((here/'delta.json').read_bytes() == delta, 'different compiler plan')
origins = ['agua-worker-call-audit-v1', 'agua-worker-nstr-entry-v5', 'x64-rom-eq-return-v3']
prior = project(origins + ['agua-worker-capacity-build-v1'])
joint = project(origins + [here.name])
need(prior.info['closure_sha256'] == 'b216bc0066c0246577bf8e78617ad63553156f87cf81c3d36bb608dacea2fa56'
     and all(joint.plan['modules'][n] == r for n,r in prior.plan['modules'].items())
     and joint.plan['targets'][:170] == prior.plan['targets']
     and joint.plan['order'][:7642] == prior.plan['order'], 'earlier kernel selection changed')
info.update(groups=groups, new_queries=sum(map(len, groups.values())),
            joint={key:joint.info[key] for key in ['modules', 'targets', 'imports', 'kernel_inputs', 'closure_sha256']},
            **FLAGS)
print(json.dumps(info,indent=2))
