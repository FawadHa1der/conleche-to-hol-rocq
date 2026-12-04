"""Final repository-only byte check and exclusive source-spec freeze."""
import copy
import re
import hashlib
import json
import os
from pathlib import Path
import stat
import sys

OUT=Path(__file__).resolve().parent;CLOUD=OUT.parents[1];REPO=CLOUD.parent.parent
def sha(b):return hashlib.sha256(b).hexdigest()
def read(p):
    assert p.resolve(strict=True)==p and stat.S_ISREG(p.lstat().st_mode)
    return p.read_bytes()
def write(p,v):
    with p.open('x')as f:json.dump(v,f,indent=2,sort_keys=True);f.write('\n')
def deny(event,args):
    if event in ('subprocess.Popen','os.system','os.fork','os.posix_spawn'):raise AssertionError('no subprocesses')
    if event in ('open','os.scandir','os.listdir')and args and isinstance(args[0],(str,bytes,os.PathLike)):
        p=Path(os.path.abspath(os.fsdecode(args[0])))
        assert p==REPO or REPO in p.parents,'repository-only freeze'
sys.addaudithook(deny)

pins=json.loads(read(OUT/'input-pins.json'))['files']
for rel,row in pins.items():
    b=read(REPO/rel);assert sha(b)==row['sha256']and len(b)==row['bytes']
anchors=json.loads(read(OUT/'source-anchors.json'))['anchors']
for a in anchors:
    b=read(REPO/a['path']);assert sha(b)==a['source_sha256']
    span=b''.join(b.splitlines(keepends=True)[a['first_line']-1:a['last_line']])
    assert sha(span)==a['span_sha256']and span.decode()==a['text']
from test_source_spec_model import results
record=json.loads(read(OUT/'synthetic-fixture-results-v1.json'))
assert record['cases']==results and len(results)==record['case_count']==120
spec=json.loads(read(CLOUD/'native-explicit-theorem-audit-source-spec-v1.json'))
assert sha(read(REPO/spec['document']))==spec['document_sha256']
assert sha(read(REPO/spec['alias_candidate']['path']))==spec['alias_candidate']['sha256']
assert spec['proof_acceptance']is False and spec['full_port_complete']is False
assert spec['alias_candidate']['compiled']is False and spec['alias_candidate']['contains_emitter']is False
assert spec['gate_status']['original_D_both_successful_defaults']=='unmet_retained_failure'

write(OUT/'final-source-checks-v1.json',{'schema':'native_explicit_theorem_audit_final_source_checks_v1',
 'status':'retained_source_pins_anchors_and_synthetic_cases_passed',
 'input_file_count':len(pins),'source_anchor_count':len(anchors),'synthetic_cases':len(results),
 'actual_lean_runs':0,'source_spec_only':True,'emitter_implemented':False,
 'proof_acceptance':False,'runtime_acceptance':False,'full_port_complete':False})
files={}
owned=[p for p in OUT.rglob('*')if p.is_file()]
owned += [CLOUD/'NATIVE_EXPLICIT_THEOREM_AUDIT_SOURCE_SPEC_V1.md',CLOUD/'native-explicit-theorem-audit-source-spec-v1.json']
for p in sorted(owned):
    assert p.name not in ('manifest.json','source-freeze.json')
    b=read(p);files[str(p.relative_to(REPO))]={'sha256':sha(b),'bytes':len(b)}
write(OUT/'manifest.json',{'schema':'native_explicit_theorem_audit_source_packet_manifest_v1',
 'paths_relative_to':'repository_root','files':files,'file_count':len(files),
 'external_source_paths_are_authority_metadata_only':True,'source_only':True,
 'proof_acceptance':False,'runtime_acceptance':False,'full_port_complete':False})
freeze={'schema':'native_explicit_theorem_audit_source_freeze_v1',
 'status':'frozen_for_independent_source_review_not_execution',
 'manifest':{'path':str((OUT/'manifest.json').relative_to(REPO)),'sha256':sha(read(OUT/'manifest.json'))},
 'source_spec':{'path':str((CLOUD/'native-explicit-theorem-audit-source-spec-v1.json').relative_to(REPO)),
   'sha256':sha(read(CLOUD/'native-explicit-theorem-audit-source-spec-v1.json'))},
 'alias_candidate':spec['alias_candidate'],'synthetic_cases':len(results),
 'input_pins':{'path':str((OUT/'input-pins.json').relative_to(REPO)),'sha256':sha(read(OUT/'input-pins.json')),'file_count':len(pins)},
 'selected_distributed_source_files':29,'selected_git_cpp_sources':2,
 'remaining_gates':spec['gate_status'],'proof_acceptance':False,'runtime_acceptance':False,
 'resource_acceptance':False,'execution_authorization':False,'full_port_complete':False}
write(OUT/'source-freeze.json',freeze)
print(json.dumps({'source_freeze_sha256':sha(read(OUT/'source-freeze.json')),
 'manifest_sha256':freeze['manifest']['sha256'],'file_count':len(files),
 'source_spec_sha256':freeze['source_spec']['sha256'],'alias_sha256':spec['alias_candidate']['sha256']}))
