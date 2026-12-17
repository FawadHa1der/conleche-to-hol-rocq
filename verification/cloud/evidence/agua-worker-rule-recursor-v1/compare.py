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



from rocq_incremental import closure
import re

unit = 'AguaLPendingRuleRecursor'
old = saved('agua-worker-rule-histories-v1')
need(digest(old) == '67eeaf7961f1c8aa85bc3ca88c51f6f8c7039c78ece20a14c552593dd7b99eba', 'predecessor')
before = json.loads(old)
trial, info = compare(old, before['targets']+[unit])
after = json.loads(trial[0])
modules = after['modules']
need(len(before['targets']) == 25 and len(modules) == 6347 and
     all(modules[n] == v for n, v in before['modules'].items()) and
     set(modules) - before['modules'].keys() == {unit}, 'selection')
raw = Path(modules[unit]['path']).read_bytes()
need(digest(raw) == modules[unit]['sha256'] == '1c564b1151de53199ec69a12c03fd2e7b31d6629502a6351b3ba50552f5b741d', 'source')
source, query = raw.decode().split('Print Assumptions ')
need(re.findall(r'^Module (\w+)\.', source, re.M) == [unit, unit+'Resolved'], 'namespaces')
group, resolved = source.split('Module '+unit+'Resolved.')
names = ['ConLeche.'+unit+'.'+namespace+'.'+name
         for namespace,body in ((unit,group),(unit+'Resolved',resolved))
         for name in re.findall(r'^(?:Lemma|Theorem) (\w+)\b', body, re.M)]
need(len(names) == len(set(names)) == source.count('Qed.') == 36 and
     query.endswith('.\n') and query[:-2].split() == names, 'qualified queries')
delta = encode(pack(shared, *trial))
if '--stage' in sys.argv:
    with (here/'delta.json').open('xb') as f:
        f.write(delta)
need((here / 'delta.json').read_bytes() == delta, 'repacked plan')
info.update(queries=names, prior_modules=6346, closure=len(closure(modules, [unit])),
            proof_acceptance=False, full_port_complete=False)
print(json.dumps(info,indent=2))
