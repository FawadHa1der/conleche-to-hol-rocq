"""Source inspection and pure finite-channel fixtures. No environment lookup."""
import hashlib
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
NAMES = [
    'CONLECHE_AUDIT_NONCE', 'CONLECHE_AUDIT_CANDIDATE_SHA256',
    'CONLECHE_AUDIT_EMITTER_SHA256', 'CONLECHE_AUDIT_RUN_CONTRACT_SHA256',
    'CONLECHE_AUDIT_SOURCE_AUTHORITY_SHA256', 'CONLECHE_AUDIT_TOOL_AUTHORITY_SHA256',
    'CONLECHE_AUDIT_COMPILED_OBLIGATIONS_SHA256']
FIELDS = ['nonce', 'candidate', 'emitter', 'runContract', 'sourceAuthority',
          'toolAuthority', 'compiledObligations']
pins = {}


def read(relative, sha=None):
    p = ROOT / relative
    assert p.resolve() == p and p.is_file()
    a = p.stat(); data = p.read_bytes(); b = p.stat()
    signature = lambda s: (s.st_dev, s.st_ino, s.st_size, s.st_mtime_ns, s.st_ctime_ns)
    assert signature(a) == signature(b)
    h = hashlib.sha256(data).hexdigest()
    if sha is not None: assert sha == h, relative
    pins[relative] = dict(sha256=h, bytes=len(data))
    return data


def new(relative, value):
    data = (json.dumps(value, sort_keys=True, indent=2) + '\n').encode()
    p = ROOT / relative
    with p.open('xb') as f: f.write(data)
    assert p.read_bytes() == data
    return hashlib.sha256(data).hexdigest()


def hex64(value):
    return type(value) is str and len(value) == 64 and all('0' <= c <= '9' or 'a' <= c <= 'f' for c in value)


def source_model(values):
    seen, output = [], []
    for name in NAMES:
        seen.append(name)
        if name not in values or not hex64(values[name]):
            raise ValueError(name)
        output.append(values[name])
    return seen, output


source_path = str(HERE.relative_to(ROOT) / 'EmitterBindings.lean')
source = read(source_path).decode()
assert re.findall(r'\| \.(\w+) => "(CONLECHE_AUDIT_[A-Z0-9_]+)"', source) == list(zip(FIELDS, NAMES))
assert re.findall(r'← readField \.(\w+)', source) == FIELDS
assert source.count('IO.getEnv') == 1 and 'IO.getEnv variable' in source
assert 'private def readField (field : Field)' in source
assert not re.search(r'(?m)^\s*(?:import|public import|module|run_cmd|#eval)\b', source)
for forbidden in ['IO.Process', 'IO.FS', 'IO.setEnv', 'getEnvAll', 'loadDynlib', 'loadPlugin']:
    assert forbidden not in source
assert all(x in source for x in ['s.utf8ByteSize == 64', 'ch.toNat', 'decide (48 ≤ n)',
                                'decide (n ≤ 57)', 'decide (97 ≤ n)', 'decide (n ≤ 102)'])
io_path = 'verification/cloud/evidence/native-tool-observer-interface-v1/sources/conagua/Init/System/IO.lean'
old_pins = json.loads(read('verification/cloud/evidence/native-explicit-theorem-audit-source-v1/input-pins.json',
                          '92fbd2a0715762804b57c0cdfdcdcc74845ad77abb45dc2ba46063e30b030b5e'))
io_source = read(io_path, old_pins['files'][io_path]['sha256']).decode()
assert '@[extern "lean_io_getenv"] opaque getEnv (var : @& String) : BaseIO (Option String)' in io_source
alias = 'verification/cloud/evidence/native-explicit-theorem-audit-source-v1/NativeExplicitAuditV1.lean'
read(alias, '4401163bf7ed70bbb8c67779b12904f225a625d70c482171eb3336227efb1570')
read('verification/cloud/native-explicit-theorem-audit-source-spec-v1.json', '961ff2200fd21fd41f28518c1e2384b37fdcbcf21f6b30f90c8f7a2ebb0dc527')
read('verification/cloud/native-explicit-theorem-transport-source-v1.json', 'b6fda6b9b05a33e2ce3b9a5cb887ccd27391fa93b6212a00faf6ea53953864ef')
read('verification/cloud/native-explicit-theorem-transport-independent-source-review-v1.json', 'b5c7682d8c11f2fdea27f8ada28a1d7903e150d81d3e8537d0f8cdd7f1014c2f')
doc = 'verification/cloud/NATIVE_EXPLICIT_THEOREM_EMITTER_BINDINGS_SOURCE_V1.md'
read(doc)
cases = []
for ch in '0123456789abcdef':
    cases.append(dict(case='allowed repeated ' + ch, passed=hex64(ch * 64)))
cases.append(dict(case='mixed allowed exact boundary', passed=hex64('0123456789abcdef' * 4)))
for value in ['', '0'*63, '0'*65, 'A'*64, '０'*64, '٠'*64, 'é'*64,
              '0'*63+'\x00', '0'*63+'\n', '0'*63+' ', '0'*63+'\ud800', None, True, 0]:
    cases.append(dict(case='reject ' + repr(value), passed=not hex64(value)))
for i in range(64):
    for bad in ['A', 'g', '\x00']:
        value = list('a'*64); value[i] = bad
        cases.append(dict(case=f'position {i} invalid {bad!r}', passed=not hex64(''.join(value))))
valid = {name: ('0123456789abcdef'*4) for name in NAMES}
seen, values = source_model(valid)
cases.append(dict(case='all exact names read once in order', passed=seen == NAMES and values == list(valid.values())))
valid['UNRELATED_SECRET'] = 'not read or returned'
cases.append(dict(case='no enumeration or unrelated value read', passed=source_model(valid) == (seen, values)))
for name in NAMES:
    for operation in ['missing', 'bad']:
        changed = dict(valid)
        if operation == 'missing': del changed[name]
        else: changed[name] = 'f'*63
        try:
            source_model(changed); passed = False
        except ValueError as e: passed = str(e) == name
        cases.append(dict(case=operation+' '+name, passed=passed))
assert all(x['passed'] for x in cases)
for path, row in dict(pins).items(): read(path, row['sha256'])
base = str(HERE.relative_to(ROOT))
new(base + '/pure-cases.json', dict(schema='native_emitter_bindings_pure_cases_v1', cases=cases,
    total=len(cases), passed=len(cases), Lean_fragment_executed=False, environment_read=False, full_port_complete=False))
new(base + '/input-pins.json', dict(schema='native_emitter_bindings_input_pins_v1', files=pins))
report = 'verification/cloud/native-explicit-theorem-emitter-bindings-source-v1.json'
report_sha = new(report, dict(schema='native_explicit_theorem_emitter_bindings_source_v1',
    status='source_candidate_for_independent_review', environment_names=NAMES,
    value_type='exactly_64_lowercase_ASCII_hex_bytes_required', observed_values=None,
    aliases_unchanged=True, import_delta=[], M1_grammar_delta=[],
    header_authorities_fixed=[dict(id='source-authority-manifest', kind='source-manifest'),
                              dict(id='tool-provider-authority-manifest', kind='tool-provider-manifest')],
    provider_ref_proposal='origin: followed by canonical JSON of observed local/imported origin; lookup label only',
    externally_echoed_bindings_are_observations=False,
    provider_table_and_completeness_authenticated=False,
    source=dict(path=source_path, sha256=pins[source_path]['sha256']),
    document=dict(path=doc, sha256=pins[doc]['sha256']), pure_cases=len(cases),
    Lean_compiled=False, actual_execution=False, runtime_acceptance=False,
    proof_acceptance=False, sourceAuditComplete_observed=False, original_D_satisfied=False,
    resource_acceptance=False, full_port_complete=False))
files = {}
for path in [doc, report] + [str(p.relative_to(ROOT)) for p in sorted(HERE.iterdir()) if p.is_file()]:
    read(path); files[path] = pins[path]
manifest_path = base + '/manifest.json'
manifest_sha = new(manifest_path, dict(schema='native_emitter_bindings_source_manifest_v1', files=files,
                                      source_only=True, full_port_complete=False))
freeze_sha = new(base + '/source-freeze.json', dict(schema='native_emitter_bindings_source_freeze_v1',
    report=dict(path=report, sha256=report_sha), manifest=dict(path=manifest_path, sha256=manifest_sha),
    source=dict(path=source_path, sha256=pins[source_path]['sha256']),
    actual_execution_authorized=False, full_port_complete=False))
print(json.dumps(dict(report=report_sha, manifest=manifest_sha, freeze=freeze_sha,
                      pure_cases=len(cases)), indent=2))
