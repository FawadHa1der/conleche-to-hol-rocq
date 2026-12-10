"""Seal finite source/fixture/control bytes; never observe production artifacts."""
from pathlib import Path
from datetime import datetime,timezone
import ast
import hashlib
import json

HERE=Path(__file__).resolve().parent
C=HERE.parents[1]
ROOT=C.parents[1]
V1=HERE.parent/'hol-stage2-artifact-observer-source-v1'
def digest(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def write(path,value):
    with path.open('x')as stream:json.dump(value,stream,sort_keys=True,indent=2);stream.write('\n')
def ref(path):return {'path':str(path),'sha256':digest(path)}

prior=C/'hol_stage2_artifact_observer_v1.py'
source=C/'hol_stage2_artifact_observer_v2.py'
assert digest(prior)=='fec9467d620ba754e253fa1b0adfae7c496eb057c38771a8c131ba4efcd85aff'
assert digest(source)=='bd9240c00b72f7be9227f7be047847bf71b51f2042fc26f436d2f07dbe6501b6'
negative=V1/'independent-review-parser-v1/review-result-v1.json'
assert digest(negative)=='e57e497bf012173ed73d28901a4c45ce87f46c2914f7c5fae717cbe23bac3140'
tests=json.loads((HERE/'own-test-results-attempt02.json').read_text())
assert tests['all_passed']is True and tests['tests']==41 and tests['source_sha256']==digest(source)
old=ast.parse(prior.read_text());new=ast.parse(source.read_text())
def definitions(tree):return {n.name:ast.dump(n,include_attributes=False)for n in tree.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
od,nd=definitions(old),definitions(new)
changed=sorted(k for k in od.keys()&nd.keys()if od[k]!=nd[k])
assert changed==['_Capture','_OS','path_text']
old_capture=next(n for n in old.body if isinstance(n,ast.ClassDef)and n.name=='_Capture')
new_capture=next(n for n in new.body if isinstance(n,ast.ClassDef)and n.name=='_Capture')
om,nm=definitions(old_capture),definitions(new_capture)
changed_methods=sorted(k for k in om.keys()&nm.keys()if om[k]!=nm[k])
assert changed_methods==['bind','open_canonical','raw_identity','resolve']
assert sorted(nm.keys()-om.keys())==['entry_identity','record_identity']
conservation={'schema':'hol_stage2_artifact_observer_source_conservation_v2','prior_source':ref(prior),'source':ref(source),
 'changed_top_level_definitions':changed,'changed_capture_methods':changed_methods,'new_capture_methods':sorted(nm.keys()-om.keys()),
 'unchanged_capture_methods':sorted(k for k in om if om[k]==nm[k]),
 'unchanged_top_level_definitions':sorted(k for k in od if od[k]==nd[k]),
 'old_negative_review_preserved':ref(negative),'proof_acceptance':False,'full_port_complete':False}
write(HERE/'conservation-v2.json',conservation)
status={'schema':'hol_stage2_artifact_observer_source_status_v2','source':ref(source),'prior_source':ref(prior),
 'prior_blocked_review':ref(negative),'own_tests':ref(HERE/'own-test-results-attempt02.json'),'own_test_count':41,
 'independent_review':None,'cli':'unconditionally_closed','source_candidate_ready':False,'ready':False,
 'execution_authorized':False,'activation_authorized':False,'proof_acceptance':False,'full_port_complete':False,
 'actual_catalog':None,'actual_native_interpreter_origin':None,'actual_observation':None,'actual_job_receipt':None,'actual_root_activation':None,
 'frozen265_compatibility_refusal_preserved':True,'recorded_utc':datetime.now(timezone.utc).isoformat()}
candidate=C/'hol-stage2-artifact-observer-source-candidate-v2.json';write(candidate,status)
paths=list(HERE.iterdir())+[candidate,source,prior,C/'HOL_STAGE2_ARTIFACT_OBSERVER_SOURCE_V2.md',C/'HOL_STAGE2_ARTIFACT_OBSERVER_SOURCE_V1.md',
 C/'hol_stage2_linux_binding_v1.py',C/'hol-dynamic-stage2-linux-binding-root-source-preservation-v1.json']
paths+=list((V1/'independent-review-parser-v1').iterdir())
paths+=[V1/name for name in('source-status-v1.json','own-test-results-v1.json','test_artifact_observer_v1.py','test_artifact_observer_owned_files_v1.py')]
assert all(p.is_file()and not p.is_symlink()for p in paths)
checked={str(p):digest(p)for p in sorted(set(paths))}
manifest={'schema':'hol_stage2_artifact_observer_source_manifest_v2','checked_files':checked,'file_count':len(checked),
 'total_bytes':sum(Path(p).stat().st_size for p in checked),'scope':'finite source, fictional fixture, and preserved control bytes only',
 'candidate':ref(candidate),'proof_acceptance':False,'full_port_complete':False}
write(HERE/'manifest-v2.json',manifest)
freeze={'schema':'hol_stage2_artifact_observer_source_freeze_v2','manifest':ref(HERE/'manifest-v2.json'),'source':ref(source),
 'candidate':ref(candidate),'recorded_utc':datetime.now(timezone.utc).isoformat(),'source_only':True,
 'execution_authorized':False,'activation_authorized':False,'proof_acceptance':False,'full_port_complete':False}
write(HERE/'freeze-v2.json',freeze)
print(json.dumps({'source':digest(source),'candidate':digest(candidate),'manifest':digest(HERE/'manifest-v2.json'),
 'freeze':digest(HERE/'freeze-v2.json'),'files':len(checked),'total_bytes':manifest['total_bytes'],'own_tests':41,'full_port_complete':False},sort_keys=True))
