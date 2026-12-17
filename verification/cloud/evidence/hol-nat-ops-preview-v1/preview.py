"""Check row 287 against the projected registry, without running proof tools."""
import hashlib
import json
from pathlib import Path
import sys

cloud = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(cloud))
from check_hol_stage3_delta import source_bindings
import hol_knot_nat_ops as ops
import hol_knot_post_pins as predecessor
from replay_hol_stage2 import checked_bytes, require


root = Path('/workspace/.proof-native/hol-rows-167-197-v1')
h197 = 'cb7287bd77aded3dd06820bf6d632b49c5901aa2b51948050818a8493d47ad42'
prior = json.loads(checked_bytes(root / 'knot-result.json', h197))
earlier = prior['baseline_units'] + prior['loaded_units']
inputs = {}
proposed, _, future, _ = predecessor.extension(earlier, inputs, 286)
expected = json.loads((cloud / 'evidence/hol-post-handoff-v1/independent-preview.json').read_bytes())
raw = (json.dumps(proposed, indent=2, sort_keys=True) + '\n').encode()
require(hashlib.sha256(raw).hexdigest() == expected['plan_sha256']
        and len(earlier + future) == expected['expected_registered_units'] == 734,
        'different forecast through row 286')
ops.bind(inputs)
plan = predecessor.pins.sources.select(287, 355, earlier + future, inputs)
source_bindings(cloud.parents[1] / 'hol-light', plan)
observer = ops.render(plan)
require(len(plan['ordered_sources']) == 69 and len(plan['expected_exact_exports']) == 294
        and len(plan['expected_exact_declaration_bindings']) == 26
        and not plan['expected_type_bindings'] and not plan['expected_abbreviations']
        and all(x['kind'] == 'new_definition' for x in plan['expected_exact_declaration_bindings']),
        'wrong operation batch')
print(json.dumps(dict(first=287, last=355, sources=len(plan['ordered_sources']),
                      projected_prior_units=len(earlier + future), predecessor_result_sha256=h197,
                      prior_plan_sha256=expected['plan_sha256'], observer_sha256=hashlib.sha256(observer).hexdigest(),
                      exports=len(plan['expected_exact_exports']), declarations=len(plan['expected_exact_declaration_bindings']),
                      operations=ops.selected(plan), preview_only=True, proof_acceptance=False,
                      full_port_complete=False), indent=2, sort_keys=True))
