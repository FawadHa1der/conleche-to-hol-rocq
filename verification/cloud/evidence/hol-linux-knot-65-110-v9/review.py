from collections import Counter
import hashlib
import json
from pathlib import Path
import sys

sys.setrecursionlimit(10000)
sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from replay_hol_knot import terms, final_state

here = Path(__file__).resolve().parent
build = Path('/workspace/.proof-native') / here.name
read = lambda path: json.loads(path.read_bytes())
sha = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
old = here.parent / 'hol-linux-stage3-single-v1/component-review.json'
prev = read(old)
review = read(here / 'checked-replay.json')
result = read(build / 'knot-result.json')
audit = read(build / 'knot-audit.json')
plan = read(build / 'knot-plan.json')
attempt = Path(result['commands'][-1]['attempt'])
assert review['audit_reproduced'] and prev['component_replay_accepted']
assert result['stage3_review_sha256'] == sha(old)
assert [s['order'] for s in plan['ordered_sources']] == list(range(65,111))
for key, path in [('result',build/'knot-result.json'), ('plan',build/'knot-plan.json'),
                  ('audit',build/'knot-audit.json'), ('runtime_log',attempt/'command.log')]:
    assert sha(path) == review[key+'_sha256']
for record in (review, result, audit, plan):
    assert record['proof_acceptance'] is False and record['full_port_complete'] is False
assert len(result['commands']) == review['commands'] == 26
assert read(here/'terminal-tool-return.json')['result']['exit_code'] == 0
with (attempt / 'command.log').open('rb') as stream:
    lines = [l.decode().rstrip('\n') for l in stream
             if l.startswith(b'CLOUD_STAGE2_STATE_') and l.split(b'\t',2)[1] == b'KNOT']
state = final_state(lines)
assert lines[-1] == 'CLOUD_STAGE2_STATE_END\tKNOT\t3\t2141\t34\t79\t2293'
for key, count in [('exports',288),('declarations',102)]:
    rows = audit[key]
    assert len(rows) == len({r['name'] for r in rows}) == review[key] == count
    changed = 0
    for row in rows:
        left, right = [terms._term(row[k]['hex'],state['types'],state['constants'],0)
                       for k in ('expected','actual')]
        terms._same(left, right, row['name'])
        changed += int(left['hex'] != right['hex'])
    assert changed == (0 if key == 'exports' else 30)
reg = audit['registrations']
bodies = Counter(reg['declaration_bodies'].values())
assert bodies == {'new_definition':60,'new_recursive_definition':42}
assert len(reg['new_types']) == 4 and len(reg['witnesses']) == len(reg['bijections']) == 8
assert len(reg['constructor_links']) == 7
assert set(reg['witnesses']) == set(audit['witnesses']) == set(plan['expected_type_witnesses'])
assert len(audit['renamings']) == 6
assert prev['mathematical_prefix_after'] == 405 and prev['registered_units_after'] == 499
assert review['registered_units'] == 548 and review['sources'] == 46
assert review['new_constants'] == 124 and review['new_definitions'] == 116
out = dict(component_replay_accepted=True, mathematical_prefix_before=405,
           mathematical_sources_added=46, mathematical_prefix_after=451,
           full_port_complete=False, proof_acceptance=False, closed_exports=288,
           declarations=102, alpha_renamed_declarations=30, bodies=bodies, new_type_operators=4, type_witnesses=8,
           registered_units_after=548, registered_units_before=499,
           new_constants=124, new_basic_definitions=116, preserved_axioms=3,
           preserved_rewrites=34, previous_review_sha256=sha(old),
           review_sha256=sha(here/'checked-replay.json'), result_sha256=review['result_sha256'])
print(json.dumps(out, sort_keys=True, indent=2))
