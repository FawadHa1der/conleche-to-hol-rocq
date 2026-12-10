"""Metadata-only freeze; no Lean or external path access."""
import hashlib
import json
from pathlib import Path
import stat

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
pins = {}


def read(path, expected=None):
    p = Path(path)
    if not p.is_absolute(): p = ROOT / p
    p.relative_to(ROOT)
    assert p.resolve() == p and stat.S_ISREG(p.lstat().st_mode)
    a = p.stat(); data = p.read_bytes(); b = p.stat()
    sig = lambda s:(s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns,s.st_ctime_ns)
    assert sig(a) == sig(b) and len(data) == b.st_size
    sha = hashlib.sha256(data).hexdigest()
    if expected is not None: assert sha == expected, str(p)
    pins[str(p.relative_to(ROOT))] = dict(sha256=sha,bytes=len(data))
    return data


def new(path, data):
    raw = (json.dumps(data,sort_keys=True,indent=2)+'\n').encode()
    p = ROOT/path
    with p.open('xb') as f:f.write(raw)
    assert p.read_bytes() == raw
    return hashlib.sha256(raw).hexdigest()


old = 'verification/cloud/evidence/native-explicit-theorem-audit-source-v1/'
inputs = json.loads(read(old+'input-pins.json','92fbd2a0715762804b57c0cdfdcdcc74845ad77abb45dc2ba46063e30b030b5e'))
manifest = json.loads(read(old+'manifest.json','059bc049585fc5850cd870595e9505ed6ffde3fea45b8fdd8dd1f8425567419d'))
for mapping in [inputs['files'],manifest['files']]:
    for path,row in mapping.items():read(path,row['sha256'])
e7base = 'verification/cloud/evidence/native-explicit-e7-source-capture-v3/'
e7 = json.loads(read(e7base+'manifest.json','ded81e41974b2c05016714d0444c64a678dff2d6afc695bb3f01f0a5395336eb'))
owners = ['sources/nightly/Init/Data/UInt/Basic.lean','sources/nightly/Init/Data/UInt/BasicAux.lean',
          'sources/nightly/Init/Data/String/Basic.lean','sources/nightly/Init/Data/String/Defs.lean']
for path in owners:read(e7base+path,e7['files'][path]['sha256'])
for path,sha in {
 'verification/cloud/native-explicit-theorem-transport-source-v1.json':'b6fda6b9b05a33e2ce3b9a5cb887ccd27391fa93b6212a00faf6ea53953864ef',
 'verification/cloud/native-explicit-theorem-transport-root-source-review-v1.json':'56c1e005912ebe8d93483306bd7152b461642197f27d3b49d7426595ad822ef9',
 'verification/cloud/native-explicit-theorem-emitter-bindings-source-v1.json':'9ecde3f418e832ebcc3ae360e8f4ddbd9fab6547c17f6da8f7596e734c069964',
}.items():read(path,sha)
result=json.loads(read(HERE/'source-fixture-results-v1.json'))
assert result['total']==result['passed']==342 and result['failed']==[]
assert result['Lean_executed'] is False and result['actual_Lean_known_answer_execution_required'] is True
for path,row in dict(pins).items():read(path,row['sha256'])
base = str(HERE.relative_to(ROOT))
pin_sha=new(base+'/input-pins.json',dict(schema='native_theorem_codec_input_pins_v1',files=pins,
                                       repository_only=True,no_external_path_dereference=True))
doc='verification/cloud/NATIVE_EXPLICIT_THEOREM_CODEC_SOURCE_V1.md'
read(doc)
sources={}
for file in ['CanonicalHash.lean','StructuralJson.lean']:
    path=base+'/'+file;read(path);sources[path]=pins[path]
report='verification/cloud/native-explicit-theorem-codec-source-v1.json'
report_sha=new(report,dict(schema='native_explicit_theorem_codec_source_v1',
    status='uncompiled_source_candidate_for_independent_review',sources=sources,
    document=dict(path=doc,sha256=pins[doc]['sha256']),
    input_pins=dict(path=base+'/input-pins.json',sha256=pin_sha),
    old_alias_sha256='4401163bf7ed70bbb8c67779b12904f225a625d70c482171eb3336227efb1570',
    import_delta=[],M1_grammar_delta=[],structural_grammar_unchanged=True,
    synthetic_cases=342,synthetic_cases_passed=True,
    test_authority='Source constructor/field coverage and Python transcription versus hashlib/canonical json; not Lean execution',
    exact_compiled_Lean_known_answer_and_roundtrip_checks_required=True,
    provider_correspondence_open=True,initializer_and_replacement_trust_open=True,
    whole_emitter_implemented=False,sourceAuditComplete_observed=False,original_D_satisfied=False,
    actual_execution=False,proof_acceptance=False,runtime_acceptance=False,
    resource_acceptance=False,full_port_complete=False))
files={}
for path in [doc,report]+[str(p.relative_to(ROOT)) for p in sorted(HERE.iterdir()) if p.is_file()]:
    read(path);files[path]=pins[path]
manifest_sha=new(base+'/manifest.json',dict(schema='native_theorem_codec_source_manifest_v1',
    files=files,source_only=True,full_port_complete=False))
freeze_sha=new(base+'/source-freeze.json',dict(schema='native_theorem_codec_source_freeze_v1',
    report=dict(path=report,sha256=report_sha),manifest=dict(path=base+'/manifest.json',sha256=manifest_sha),
    sources=sources,actual_execution_authorized=False,full_port_complete=False))
print(json.dumps(dict(report=report_sha,manifest=manifest_sha,freeze=freeze_sha,
                       bound_reference_count=len(pins),packet_members=len(files)),indent=2))
