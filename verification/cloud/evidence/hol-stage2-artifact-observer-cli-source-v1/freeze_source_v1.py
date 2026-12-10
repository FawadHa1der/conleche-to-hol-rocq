"""Finite source/control freeze; no operational observer or runner invocation."""
from datetime import datetime,timezone
from pathlib import Path
import ast
import hashlib
import json

H=Path(__file__).resolve().parent;C=H.parents[1]
def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def ref(path):return {'path':str(path),'sha256':sha(path)}
def write(path,value):
    with path.open('x')as out:json.dump(value,out,sort_keys=True,indent=2);out.write('\n')
source=C/'hol_stage2_artifact_observer_cli_v1.py';prior=C/'hol_stage2_artifact_observer_v2.py'
assert sha(source)=='59f45d85893f1a9ab38194224b92a840b089b331eefcd231954a16df6eeaeb8c'
assert sha(prior)=='bd9240c00b72f7be9227f7be047847bf71b51f2042fc26f436d2f07dbe6501b6'
root=C/'hol-stage2-artifact-observer-root-source-review-v2.json'
assert sha(root)=='4bf6d871ba52c19340d782210fad46158292278899edd2707fcd41b7ac2cde3f'
root_record=json.loads(root.read_bytes())
assert root_record['source_review_passed']is True and root_record['full_port_complete']is False
checked=dict(root_record['checked_files'])
for path,pin in checked.items():assert sha(Path(path))==pin
tests=json.loads((H/'test-results-attempt02.json').read_bytes())
assert tests['all_passed']is True and tests['tests']==52 and tests['source_sha256']==sha(source)
old,new=ast.parse(prior.read_bytes()),ast.parse(source.read_bytes())
defs=lambda tree:{n.name:ast.dump(n,include_attributes=False)for n in tree.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
a,b=defs(old),defs(new)
assert sorted(k for k in a if a[k]!=b[k])==['activate']
assert sorted(set(b)-set(a))==['_catalog_ingress','_cli_with_ops','_observe_catalog_with_ops']
assign=lambda tree:[ast.dump(n,include_attributes=False)for n in tree.body if isinstance(n,ast.Assign)]
assert assign(old)==assign(new)
imports=lambda tree:[ast.dump(n,include_attributes=False)for n in tree.body if isinstance(n,(ast.Import,ast.ImportFrom))]
assert imports(new)==imports(old)+[ast.dump(ast.Import(names=[ast.alias(name='sys')]),include_attributes=False)]
template=json.loads((H/'ordinary-command-template-v1.json').read_bytes())
assert template['command']==[None,'-I','-B',None,'--catalog',None]and template['seconds']==30 and template['outputs']==[]
assert template['rss_cap_bytes']==2**30 and template['reserve_bytes']==7*2**30 and template['reviewed_source_sha256']==sha(source)
review=json.loads((H/'reader-review-template-v1.json').read_bytes())
assert len(review)==9 and review['reader_source_sha256']==sha(source)and review['source_review_passed']is False
conservation={'schema':'hol_stage2_artifact_observer_cli_conservation_v1','prior':ref(prior),'source':ref(source),
 'changed_definition':'activate','added_definitions':sorted(set(b)-set(a)),
 'unchanged_definitions':sorted(k for k in a if a[k]==b[k]),'all_constants_unchanged':True,'only_new_import':'sys',
 'six_argument_command_preserved':True,'frozen265_unchanged':True,'proof_acceptance':False,'full_port_complete':False}
write(H/'conservation-v1.json',conservation)
candidate=C/'hol-stage2-artifact-observer-cli-source-candidate-v1.json'
write(candidate,{'schema':'hol_stage2_artifact_observer_cli_source_candidate_v1','source':ref(source),'cleared_algorithm':ref(prior),
 'prior_root_source_review':ref(root),'source_contract':ref(C/'HOL_STAGE2_ARTIFACT_OBSERVER_CLI_SOURCE_V1.md'),'own_tests':ref(H/'test-results-attempt02.json'),
 'own_test_count':52,'independent_review':None,'source_candidate_ready':False,'ready':False,
 'execution_authorized':False,'activation_authorized':False,'proof_acceptance':False,'full_port_complete':False,
 'actual_catalog':None,'actual_source_interpreter_origin':None,'actual_command':None,'actual_observation':None,'actual_ordinary_job_receipt':None,'actual_tool_terminal':None,
 'recorded_utc':datetime.now(timezone.utc).isoformat()})
paths=list(H.iterdir())+[source,prior,root,candidate,C/'HOL_STAGE2_ARTIFACT_OBSERVER_CLI_SOURCE_V1.md',C/'HOL_DYNAMIC_STAGE2_LINUX_SOURCE_CANDIDATE_V1.md',
 C/'HOL_DYNAMIC_STAGE2_LINUX_SUPERVISOR_SOURCE_V1.md',C/'HOL_DYNAMIC_STAGE2_LINUX_BINDING_SOURCE_V1.md',C/'hol_stage2_linux_binding_v1.py',C/'linux_job.py']
paths += [C/'evidence'/packet/name for packet,name in(
 ('hol-dynamic-stage2-linux-source-v1','source-input-pins-v1.json'),
 ('hol-dynamic-stage2-linux-supervisor-source-v1','source-input-pins-v1.json'),
 ('hol-dynamic-stage2-linux-binding-source-v1','source-input-pins-v1.json'))]
for path in paths:
    assert path.is_file()and not path.is_symlink(),str(path)
    pin=sha(path)
    assert str(path)not in checked or checked[str(path)]==pin
    checked[str(path)]=pin
manifest={'schema':'hol_stage2_artifact_observer_cli_source_manifest_v1','checked_files':dict(sorted(checked.items())),
 'file_count':len(checked),'total_bytes':sum(Path(p).stat().st_size for p in checked),'scope':'finite source, fixture and prior source-control bytes only',
 'proof_acceptance':False,'full_port_complete':False}
write(H/'manifest-v1.json',manifest)
write(H/'freeze-v1.json',{'schema':'hol_stage2_artifact_observer_cli_source_freeze_v1','source':ref(source),'candidate':ref(candidate),
 'manifest':ref(H/'manifest-v1.json'),'recorded_utc':datetime.now(timezone.utc).isoformat(),'source_only':True,
 'execution_authorized':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'source':sha(source),'candidate':sha(candidate),'manifest':sha(H/'manifest-v1.json'),'freeze':sha(H/'freeze-v1.json'),
 'files':len(checked),'total_bytes':manifest['total_bytes'],'tests':52,'full_port_complete':False},sort_keys=True))
