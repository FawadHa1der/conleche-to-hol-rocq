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

prior = 'x64-rom-store-prefix-v1'
old = saved(prior)
need(digest(old) == '92847a8301762184c093d6530fff0328a0904e9beb23fbcb241bfa9dcd1670ff', 'previous plan')
before = json.loads(old)
trial, info = compare(saved(here.name), before['targets'])
after = json.loads(trial[0])
name = 'X64StoreNumericBytes'
need(before['targets'] == after['targets'] and len(after['targets']) == 25 and
     set(before['modules']) == set(after['modules']) and len(after['modules']) == 1817 and
     [n for n in before['modules'] if before['modules'][n] != after['modules'][n]] == [name],
     'module or target selection')
old_row, new_row = (graph['modules'][name] for graph in (before, after))
need(new_row['imports'] == sorted(old_row['imports'] + ['X64DecodeRM']), 'new edges')
a = (native / prior / (name + '.v')).read_bytes()
b = Path(new_row['path']).read_bytes()
need(digest(a) == old_row['sha256'] and digest(b) == new_row['sha256'] ==
     '43ae8736bd1b17416d35655e779cdcf3d2a49a5262594a0b1f00ee4e28d1110d', 'sources')


def statements(raw):
    t = uncomment(raw.decode())
    need(t.count('Proof.') == t.count('Qed.') and
         not re.search(r'\b(Admitted|admit|Abort|Parameter|Hypothesis|Axiom|vm_cast_no_check|native_cast_no_check)\b', t),
         'proof inventory')
    return re.findall(r'^(?:Lemma|Theorem) \w+.*?(?=Proof\.)', t, re.M | re.S)


need(len(statements(a)) == 14 and statements(a) == statements(b), 'public statements')
need(len(re.findall(rb'^Local Lemma ', b, re.M)) == 9, 'helpers')
q = json.loads((here.parent / prior / 'queries.json').read_bytes())
need(len(q['queries']) == 7 and sum(map(len, q['queries'].values())) == 39 and
     digest(report(q['queries'])) == after['modules'][q['report']]['sha256'], 'report')
need(encode(pack(shared, *trial)) == (here / 'delta.json').read_bytes(), 'repacked plan')
info.update(queries=39, preserved_statements=14, local_helpers=9, proof_acceptance=False, full_port_complete=False)
print(json.dumps(info, indent=2))
