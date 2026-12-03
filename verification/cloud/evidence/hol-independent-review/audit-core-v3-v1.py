#!/usr/bin/env python3
"""Independent read-only review of actual core-v3 execution evidence."""
from pathlib import Path
import ast
import datetime
import hashlib
import json
import sys

ROOT = Path(__file__).resolve().parents[4]
CORE = Path('/workspace/.proof-native/hol-linux-core-build-v3')
OUT = Path(__file__).with_name('core-v3-independent-review-v1.json')
assert not OUT.exists(), 'preserve earlier report'
sys.path.insert(0, str(ROOT / 'verification/cloud'))
from rebuild_hol_foundation import verify_core_result
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
read = lambda p: json.loads(Path(p).read_text())
result = verify_core_result(CORE, Path('/workspace/.proof-native/opam/conleche-linux'))
assert result['inputs'][str(ROOT / 'verification/cloud/bootstrap_hol.py')] == 'ccc8842406272d72c4252ba8d6c8e3935c8c584321fd9ccfad49d1bf4cb4c9ee'
assert len(result['source_sha256']) == 44
cached = {}
def check(path, digest):
    if path not in cached:
        cached[path] = sha(path)
    assert cached[path] == digest, path

generated = {p for entry in result['commands'] for p in entry['outputs']}
inputs = {p: h for p, h in result['inputs'].items() if p not in generated}
receipts = []
samples = 0
for entry in result['commands']:
    attempt = Path(entry['attempt'])
    assert sha(attempt / 'receipt.json') == entry['receipt_sha256']
    r = read(attempt / 'receipt.json')
    assert r['status'] == 'command_passed_not_proof_accepted' and r['exit_code'] == 0 and r['failure'] is None
    assert not r['proof_acceptance'] and not r['full_port_complete']
    assert r['command'] == entry['command'] and r['cwd'] == str(CORE)
    assert r['inputs'] == inputs and r['outputs'] == entry['outputs']
    assert set(r['expected_outputs']) == set(r['outputs'])
    assert str(Path(r['command'][0]).resolve()) == r['executable']['path']
    check(r['executable']['path'], r['executable']['sha256'])
    for path, digest in {**r['inputs'], **r['outputs']}.items():
        check(path, digest)
    inputs.update(r['outputs'])
    for name, digest in r['evidence_files'].items():
        assert Path(name).name == name and sha(attempt / name) == digest
    request = read(attempt / 'request.json')
    for key in ('command', 'cwd', 'executable', 'inputs', 'expected_outputs', 'runner_sha256', 'policy'):
        assert r[key] == request[key]
    before, after = read(attempt / 'admission.json'), read(attempt / 'final-memory.json')
    policy = r['policy']
    assert before['effective_headroom_bytes'] >= policy['rss_cap_bytes'] + policy['reserve_bytes']
    assert r['sampled_peak_group_rss_bytes'] <= policy['rss_cap_bytes'] and r['minimum_headroom_bytes'] >= policy['reserve_bytes']
    assert [x['path'] for x in before['cgroups']] == [x['path'] for x in after['cgroups']]
    for first, last in zip(before['cgroups'], after['cgroups']):
        for key in ('oom', 'oom_kill'):
            assert first['events'].get(key, 0) == last['events'].get(key, 0)
    for line in (attempt / 'samples.jsonl').read_text().splitlines():
        sample = json.loads(line)
        samples += 1
        assert sample['memory']['effective_headroom_bytes'] >= policy['reserve_bytes']
        assert sum(x['rss_bytes'] for x in sample['members']) <= policy['rss_cap_bytes']
    if receipts:
        assert receipts[-1]['finished_utc'] <= r['started_utc']
    receipts.append(r)
assert inputs == result['inputs'] and len(receipts) == 9
assert result['commands'][6]['outputs'][str(CORE / 'kernel.byte')] == receipts[-1]['inputs'][str(CORE / 'kernel.byte')]

# Parse the raw ledger independently, translating only its serialization into
# the previously frozen independent decoder's syntax. The existing author
# CoreDecoder is not imported or used for this check.
decoder_source = ROOT / 'verification/cloud/evidence/hol-independent-review/decode_foundation_expected.py'
assert sha(decoder_source) == 'a030ee8d1d950fbad9b9fbd02ba3f8c1876ae2056ca003e63ad9c40fd84e72d1'
classes = [x for x in ast.parse(decoder_source.read_text()).body if isinstance(x, ast.ClassDef) and x.name == 'Decoder']
namespace = {}
exec(compile(ast.Module(body=classes, type_ignores=[]), str(decoder_source), 'exec'), namespace)
Decoder = namespace['Decoder']
ledger = read(CORE / 'core-ledger.json')
types = {bytes.fromhex(n).decode(): int(a) for _, n, a in ledger['registries']['CLOUD_HOL_TYPE']}
assert len(types) == len(ledger['registries']['CLOUD_HOL_TYPE']) == 11
constants = {}
class Translation:
    def __init__(self, text): self.text, self.i = text, 0
    def char(self):
        value = self.text[self.i]
        self.i += 1
        return value
    def number(self):
        start = self.i
        while self.i < len(self.text) and self.text[self.i].isdigit(): self.i += 1
        assert start < self.i
        return int(self.text[start:self.i])
    def atom(self):
        size = self.number()
        assert self.char() == ':'
        value = self.text[self.i:self.i + size]
        assert len(value) == size
        self.i += size
        return value
    def ty(self):
        kind, name = self.char(), self.atom()
        if kind == 'v': return ('var', name)
        assert kind == 't'
        count = self.number()
        assert types[name] == count and self.char() == '['
        args = tuple(self.ty() for _ in range(count))
        assert self.char() == ']'
        return ('con', name, args)
    def term(self):
        kind = self.char()
        if kind in ('V', 'C'):
            name, ty = self.atom(), self.ty()
            if kind == 'C': instance(constants[name], ty, {})
            return (kind.lower(), name, ty)
        assert kind in ('A', 'L')
        left, right = self.term(), self.term()
        assert kind != 'L' or left[0] == 'v'
        return (kind.lower(), left, right)
    def end(self): assert self.i == len(self.text)
def instance(schema, concrete, variables):
    if schema[0] == 'var':
        if schema[1] in variables: assert variables[schema[1]] == concrete
        else: variables[schema[1]] = concrete
    else:
        assert concrete[0] == 'con' and schema[1] == concrete[1] and len(schema[2]) == len(concrete[2])
        for x, y in zip(schema[2], concrete[2]): instance(x, y, variables)
def ty_text(ty):
    prefix = ('v' if ty[0] == 'var' else 't') + str(len(ty[1])) + ':' + ty[1]
    return prefix if ty[0] == 'var' else prefix + '[' + ''.join(map(ty_text, ty[2])) + ']'
def term_text(term):
    if term[0] in ('v', 'c'): return term[0] + str(len(term[1])) + ':' + term[1] + ty_text(term[2])
    return term[0] + '(' + term_text(term[1]) + ')(' + term_text(term[2]) + ')'
for _, encoded_name, encoded_type in ledger['registries']['CLOUD_HOL_CONSTANT']:
    name = bytes.fromhex(encoded_name).decode()
    assert name not in constants
    translator = Translation(bytes.fromhex(encoded_type).decode())
    constants[name] = translator.ty()
    translator.end()
assert len(constants) == 130
counts = {'AXIOM': 3, 'DEFINITION': 112, 'REWRITE': 34, 'PROOF': 1}
assert {k: len(v) for k, v in ledger['terms'].items()} == counts
opened = {}
for kind, rows in ledger['terms'].items():
    opened[kind] = 0
    for row in rows:
        translator = Translation(row['term_encoding'])
        term = translator.term()
        translator.end()
        parser = Decoder(term_text(term))
        ty, free, _ = parser.term()
        assert parser.i == len(parser.text) and ty == ('con', 'bool', ()) and len(free) == row['free_variables']
        opened[kind] += bool(free)
        if kind == 'PROOF':
            identity = ('l', ('v', 'x', ('con', 'bool', ())), ('v', 'x', ('con', 'bool', ())))
            assert not free and term[0] == 'a' and term[1][0] == 'a' and term[1][1][:2] == ('c', '=')
            assert term[1][2] == term[2] == identity
report = {
    'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'status': 'actual_core_v3_receipts_and_mathematical_ledger_independently_checked',
    'bootstrap_result_sha256': sha(CORE / 'bootstrap-result.json'),
    'core_ledger_sha256': sha(CORE / 'core-ledger.json'),
    'driver_sha256': sha(ROOT / 'verification/cloud/bootstrap_hol.py'),
    'source_files_verified': 44, 'command_receipts_verified': 9,
    'final_input_output_inventory_entries': len(result['inputs']),
    'independent_resource_samples_checked': samples, 'serial_nonoverlap': True,
    'raw_log_sha256': sha(Path(result['bootstrap_attempt']) / 'command.log'),
    'runtime_child_exit_code': receipts[-1]['exit_code'],
    'runtime_elapsed_seconds': receipts[-1]['elapsed_seconds'],
    'runtime_sampled_peak_rss_bytes': receipts[-1]['sampled_peak_group_rss_bytes'],
    'term_counts': counts, 'terms_with_free_variables': opened,
    'type_registry_count': len(types), 'constant_registry_count': len(constants),
    'all_150_terms_structurally_decoded_typed_and_free_variables_recomputed': True,
    'all_constant_occurrences_valid_instances_of_registered_types': True,
    'closed_bool_identity_reflexivity_witness_verified': True,
    'review_method': 'Reviewed shared verifier and reran it; separately rechecked all raw receipt linkage, hashes, exact growing inputs, serial resource evidence and decoded actual ledger through independently translated frozen Decoder. No author CoreDecoder imported.',
    'scope': 'Fresh exact HOL core bootstrap and source-defined axiom auditor only. No project-baseline, 446-unit registry, stage2, native correspondence or full-port acceptance.',
    'proof_tools_invoked_by_reviewer': False, 'proof_acceptance': False, 'full_port_complete': False
}
with OUT.open('x') as f:
    json.dump(report, f, indent=2)
    f.write('\n')
print(json.dumps(report, indent=2))
