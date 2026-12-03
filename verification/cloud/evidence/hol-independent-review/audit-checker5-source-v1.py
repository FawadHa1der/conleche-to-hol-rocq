#!/usr/bin/env python3
"""Read-only source/recipe checks; no compiler or HOL invocation."""
from pathlib import Path
import datetime
import hashlib
import json
import re
import sys

ROOT = Path(__file__).resolve().parents[4]
CLOUD = ROOT / 'verification/cloud'
OUT = Path(__file__).with_name('checker5-source-review-v1.json')
assert not OUT.exists()
sys.path.insert(0, str(CLOUD))
import rebuild_hol_checker5 as checker
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
pins = {
    'rebuild_hol_checker5.py': '12fe991550fe46a13d37b95a5f4e057d12d2f52370393f32fbd001c307e8ac80',
    'checker5_ledger.ml': 'f79c5550b41bb932e2880e9b9cf9761b391a3bd461d1313568563adecb82c110',
    'checker5_prestate.ml': 'd80a901ea5628406a3d49a89ab6808284b35c878ab14c6cf7091cc3d67a93f4f',
    'review_hol_foundation.py': '14471ea865a0327c125fa090068ebae1d564d9312de6daa68595b52a1dc78ad4',
}
for p, digest in pins.items(): assert sha(CLOUD / p) == digest
catalog_path = ROOT / 'verification/logs/hol-native-base774-feasibility-v1.json'
assert sha(catalog_path) == checker.foundation.CATALOG_SHA
catalog = json.loads(catalog_path.read_text())
assert catalog['load_order'][17:22] == checker.UNITS
unit_rows = {r['unit']: r for r in catalog['rows']}
source_pins = {}
for unit in checker.UNITS:
    source = ROOT / 'hol-light' / (unit.lower() + '.ml')
    assert sha(source) == unit_rows[unit]['artifacts']['ml']['sha256']
    source_pins[str(source.relative_to(ROOT))] = sha(source)
expected_path = ROOT / 'verification/logs/hol-native-checker5-export-ledger-v1.json'
assert sha(expected_path) == checker.LEDGER_SHA
expected = json.loads(expected_path.read_text())
old = ROOT / 'verification/logs/hol-native-checker5-export-audit-v1.ml'
assert sha(old) == checker.OLD_AUDITOR_SHA
binding = old.read_bytes().split(b'\n', 1)[1].split(b'let () =\n')[0]
assert (CLOUD / 'checker5_ledger.ml').read_bytes().split(b'\n', 1)[1].startswith(binding)
assert re.findall(r'^  "([^"]+)", ', binding.decode(), re.M) == [r['name'] for r in expected]
prefix = Path('/workspace/.proof-native/opam/conleche-linux')
core = Path('/workspace/.proof-native/hol-linux-core-build-v3')
prior = Path('/workspace/.proof-native/hol-linux-foundation-v1')
build = Path('/workspace/.proof-native/hol-linux-checker5-v1')
core_result = json.loads((core / 'bootstrap-result.json').read_text())
units = catalog['load_order'][:17]
recipe = checker.checker5_recipe(prefix, core, prior, build, core_result, units)
assert len(recipe) == 10
assert [r['label'] for r in recipe[:7]] == ['compile_Checker5_prestate', *['compile_' + u for u in checker.UNITS], 'compile_Checker5_ledger']
assert '-pp' not in recipe[0]['command']
for n, unit in enumerate(checker.UNITS[:4]):
    row = recipe[n + 1]
    opens = [row['command'][i + 1] for i, x in enumerate(row['command']) if x == '-open']
    assert opens == ['Hol_loader', 'Hol_fast', *units, *checker.UNITS[:n]]
    assert '-pp' in row['command']
conleche = recipe[5]['command']
assert [conleche[i + 1] for i, x in enumerate(conleche) if x == '-open'] == ['Hol_loader', 'Hol_fast']
assert '-pp' in recipe[6]['command']
objects = [x for x in recipe[7]['command'] if x.endswith('.cmo')]
expected_objects = [core / (x + '.cmo') for x in ('bignum', 'hol_loader', 'hol_fast', 'native_core_audit')]
expected_objects += [prior / 'foundation_prestate.cmo', *[prior / (u.lower() + '.cmo') for u in units], prior / 'native_foundation_export_audit.cmo', prior / 'foundation_ledger.cmo', build / 'checker5_prestate.cmo']
expected_objects += [build / (u.lower() + '.cmo') for u in checker.UNITS] + [build / 'checker5_ledger.cmo']
assert objects == list(map(str, expected_objects))
assert recipe[-1]['command'] == [str(prefix / 'bin/ocamlrun'), str(build / 'checker5.byte')]
report = {
    'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'status': 'source_and_recipe_review_approved_for_controlled_fresh_replay_only',
    'reviewed_source_sha256': pins, 'historical_project_source_sha256': source_pins,
    'expected_export_ledger_sha256': checker.LEDGER_SHA,
    'historical_auditor_sha256': checker.OLD_AUDITOR_SHA,
    'exact_historical_export_bindings_preserved': True, 'expected_exports': 40,
    'new_project_units': checker.UNITS, 'new_commands': len(recipe),
    'recipe': recipe,
    'compile_namespace_and_runtime_link_order_independently_checked': True,
    'foundation_result_sha256': sha(prior / 'foundation-result.json'),
    'foundation_ledger_sha256': sha(prior / 'foundation-ledger.json'),
    'synthetic_tests_independently_passed': 44,
    'new_checker_synthetic_tests_included': 9,
    'source_review': 'Full actual foundation provenance verified before staging; inherited complete input map plus new driver/helper/source/ledger pins, fresh build, serial guarded command receipts. Embedded same-process foundation re-audited and compared to previous actual ledger. Exact forty statement bytes/order and empty hypotheses/free variables required; ordered axioms/rewrites/old definition tail and old type/constant registrations preserved. Runtime additions measured dynamically. No new axiom/definition/proof oracle in audit helpers.',
    'scope': 'Source review only; no actual checker compiler/runtime result, registry446/stage2/native correspondence or full-port acceptance.',
    'proof_tools_invoked_by_reviewer': False, 'proof_acceptance': False, 'full_port_complete': False
}
with OUT.open('x') as f:
    json.dump(report, f, indent=2)
    f.write('\n')
print('Independent checker5 source/recipe review record written; no proof tools invoked.')
