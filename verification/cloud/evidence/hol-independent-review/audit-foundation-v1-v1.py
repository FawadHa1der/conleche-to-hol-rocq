#!/usr/bin/env python3
"""Independent read-only actual foundation replay corroboration."""
from pathlib import Path
import ast
import datetime
import hashlib
import json
import sys

ROOT = Path(__file__).resolve().parents[4]
CORE = Path('/workspace/.proof-native/hol-linux-core-build-v3')
BUILD = Path('/workspace/.proof-native/hol-linux-foundation-v1')
OUT = Path(__file__).with_name('foundation-v1-independent-review-v1.json')
assert not OUT.exists()
sys.path.insert(0, str(ROOT / 'verification/cloud'))
from review_hol_foundation import verify_foundation_result
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
read = lambda p: json.loads(Path(p).read_text())
result, ledger, receipts = verify_foundation_result(CORE, Path('/workspace/.proof-native/opam/conleche-linux'), BUILD)
assert len(receipts) == 23 and len(ledger['exports']) == 416
sample_count = 0
for index, (entry, receipt) in enumerate(zip(result['commands'], receipts)):
    attempt = Path(entry['attempt'])
    assert receipt['exit_code'] == 0 and receipt['failure'] is None
    if index:
        assert receipts[index - 1]['finished_utc'] <= receipt['started_utc']
    admission, final = read(attempt / 'admission.json'), read(attempt / 'final-memory.json')
    policy = receipt['policy']
    assert admission['effective_headroom_bytes'] >= policy['rss_cap_bytes'] + policy['reserve_bytes']
    assert receipt['sampled_peak_group_rss_bytes'] <= policy['rss_cap_bytes'] and receipt['minimum_headroom_bytes'] >= policy['reserve_bytes']
    assert [r['path'] for r in admission['cgroups']] == [r['path'] for r in final['cgroups']]
    for a, b in zip(admission['cgroups'], final['cgroups']):
        for key in ('oom', 'oom_kill'):
            assert a['events'].get(key, 0) == b['events'].get(key, 0)
    for line in (attempt / 'samples.jsonl').read_text().splitlines():
        row = json.loads(line)
        sample_count += 1
        assert row['memory']['effective_headroom_bytes'] >= policy['reserve_bytes']
        assert sum(p['rss_bytes'] for p in row['members']) <= policy['rss_cap_bytes']

# Reuse the frozen independent decoder class without its module-level writes.
decoder_path = ROOT / 'verification/cloud/evidence/hol-independent-review/decode_foundation_expected.py'
assert sha(decoder_path) == 'a030ee8d1d950fbad9b9fbd02ba3f8c1876ae2056ca003e63ad9c40fd84e72d1'
namespace = {}
node = next(n for n in ast.parse(decoder_path.read_text()).body if isinstance(n, ast.ClassDef) and n.name == 'Decoder')
exec(compile(ast.Module(body=[node], type_ignores=[]), str(decoder_path), 'exec'), namespace)
Decoder = namespace['Decoder']
sys.setrecursionlimit(10000)
expected_path = ROOT / 'verification/logs/hol-native-foundation17-export-ledger-v1.json'
assert sha(expected_path) == '12c85905d1bc4758c409354df10acb7c301f688da595ad69b26d165bba2ea207'
expected = read(expected_path)
log_path = Path(result['replay_attempt']) / 'command.log'
lines = log_path.read_text().splitlines()
actual_exports = [line.removeprefix('[NATIVE FOUNDATION EXPORT] ').split() for line in lines if line.startswith('[NATIVE FOUNDATION EXPORT] ')]
assert actual_exports == [[r['name'], r['conclusion_hex']] for r in expected]
assert [line.split('\t')[1:] for line in lines if line.startswith('CLOUD_FOUNDATION_CLOSED\t')] == [[r['name'], '0', '0'] for r in expected]
for name, encoded in actual_exports:
    parser = Decoder(bytes.fromhex(encoded).decode('ascii'))
    ty, free, _ = parser.term()
    assert parser.i == len(parser.text) and ty == ('con', 'bool', ()) and not free, name

counts = {'AXIOM': 3, 'DEFINITION': 275, 'REWRITE': 34}
assert {k: len(v) for k, v in ledger['terms'].items()} == counts
opened = {}
for kind, rows in ledger['terms'].items():
    opened[kind] = 0
    for row in rows:
        parser = Decoder(row['conclusion_encoding'])
        ty, free, _ = parser.term()
        assert parser.i == len(parser.text) and ty == ('con', 'bool', ()) and len(free) == row['free_variables']
        opened[kind] += bool(free)
assert ledger['new_definitions_observed'] == 163

# Independently translate the previously audited core ledger to compare actual
# ordered axiom/rewrite lists and exact old-definition tail across executions.
core = read(CORE / 'core-ledger.json')
types = {bytes.fromhex(n).decode(): int(a) for _, n, a in core['registries']['CLOUD_HOL_TYPE']}
constants = {}
translation_source = Path(__file__).with_name('audit-core-v3-v1.py')
wanted = {'Translation', 'instance', 'ty_text', 'term_text'}
tree = ast.parse(translation_source.read_text())
defs = [n for n in tree.body if isinstance(n, (ast.ClassDef, ast.FunctionDef)) and n.name in wanted]
env = {'types': types, 'constants': constants}
exec(compile(ast.Module(body=defs, type_ignores=[]), str(translation_source), 'exec'), env)
Translation = env['Translation']
for _, name, encoded in core['registries']['CLOUD_HOL_CONSTANT']:
    parser = Translation(bytes.fromhex(encoded).decode())
    constants[bytes.fromhex(name).decode()] = parser.ty()
    parser.end()
for kind in ('AXIOM', 'DEFINITION', 'REWRITE'):
    translated = []
    for row in core['terms'][kind]:
        parser = Translation(row['term_encoding'])
        translated.append(env['term_text'](parser.term()))
        parser.end()
    actual = [row['conclusion_encoding'] for row in ledger['terms'][kind]]
    assert (actual[-len(translated):] if kind == 'DEFINITION' else actual) == translated
foundation_types = {bytes.fromhex(n).decode(): int(a) for _, n, a in ledger['state']['CLOUD_FOUNDATION_TYPE']}
assert len(foundation_types) == 14 and all(foundation_types[n] == a for n, a in types.items())
foundation_constants = {}
for _, n, encoded in ledger['state']['CLOUD_FOUNDATION_CONSTANT']:
    parser = Decoder(bytes.fromhex(encoded).decode())
    foundation_constants[bytes.fromhex(n).decode()] = parser.ty()
    assert parser.i == len(parser.text)
assert len(foundation_constants) == 297 and all(foundation_constants[n] == ty for n, ty in constants.items())
report = {
    'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'status': 'actual_foundation416_receipts_exports_and_state_independently_corroborated',
    'foundation_result_sha256': sha(BUILD / 'foundation-result.json'),
    'foundation_ledger_sha256': sha(BUILD / 'foundation-ledger.json'),
    'raw_runtime_log_sha256': sha(log_path),
    'command_receipts_verified': 23, 'fresh_foundation_source_units': 17,
    'final_inventory_entries': len(result['inputs']), 'independent_resource_samples_checked': sample_count,
    'serial_nonoverlap': True, 'all_child_exit_codes_zero': True,
    'runtime_child_seconds': receipts[-1]['elapsed_seconds'],
    'runtime_sampled_peak_rss_bytes': receipts[-1]['sampled_peak_group_rss_bytes'],
    'actual_exports_exactly_matched_and_structurally_decoded': 416,
    'all_export_hypotheses_and_free_variable_counts_zero': True,
    'state_term_counts': counts, 'state_terms_with_free_variables': opened,
    'actual_ordered_axioms_and_rewrites_equal_core': True,
    'actual_old_definition_tail_equal_core': True, 'new_definitions_observed': 163,
    'core_type_constant_registries_preserved': True,
    'type_registry_count': 14, 'constant_registry_count': 297,
    'verifier_source_sha256': sha(ROOT / 'verification/cloud/review_hol_foundation.py'),
    'review_method': 'Source-reviewed exact reconstructed receipt verifier and ran it; separately checked raw actual export log, closedness rows, typed term decoding, core/foundation ordered registry comparison, and resource receipts. Existing decoder class extracted without module-level writes.',
    'scope': 'Fresh 17-unit foundation and its exact 416 historical export statements. No historical 446-runtime registry, checker5, stage2, native correspondence or full-port acceptance.',
    'proof_tools_invoked_by_reviewer': False, 'proof_acceptance': False, 'full_port_complete': False
}
with OUT.open('x') as f:
    json.dump(report, f, indent=2)
    f.write('\n')
print(json.dumps(report, indent=2))
