"""Fixed-source capture successor from root-supplied corrected census metadata.
Never opens the supplied binding path or any selected payload leaf.
"""
import ast,difflib,hashlib,json,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
OLD=E/'persistent-string-promotion-boundary-preparation-source-v1';NEW=E/'persistent-string-promotion-boundary-preparation-source-v2'
OLD_SHA='6812dc9e246a508b648ba0c420ac0aabf7a02f81a72e64cb21863808712d54ac'
def digest(raw):return hashlib.sha256(raw).hexdigest()
def put(p,raw):
    with p.open('xb')as f:f.write(raw)
    return {'path':str(p),'sha256':digest(raw)}
def save(p,v):return put(p,(json.dumps(v,sort_keys=True,indent=2)+'\n').encode())
assert len(sys.argv)==5,'corrected binding path SHA count byte census required'
binding_path,binding_sha,count_text,bytes_text=sys.argv[1:];count=int(count_text);total=int(bytes_text)
assert binding_path.startswith(str(E)+'/')and str(Path(binding_path))==binding_path and '..'not in Path(binding_path).parts
assert len(binding_sha)==64 and all(c in '0123456789abcdef'for c in binding_sha)and 0<count<=8192 and 0<total<=2*2**30
binding_relative=str(Path(binding_path).relative_to(E));base=(OLD/'prepare.py').read_bytes();assert digest(base)==OLD_SHA
changes=[("SELF=E/'persistent-string-promotion-boundary-preparation-source-v1/prepare.py'","SELF=E/'persistent-string-promotion-boundary-preparation-source-v2/prepare.py'"),("ATTEMPT=E/'persistent-string-promotion-boundary-preparation-v1'","ATTEMPT=E/'persistent-string-promotion-boundary-preparation-v2'"),("REQUEST=C/'persistent-string-promotion-boundary-preparation-root-disposition-v1.json'","REQUEST=C/'persistent-string-promotion-boundary-preparation-root-disposition-v2.json'"),("RUNNER_REVIEW=C/'persistent-string-promotion-boundary-preparation-root-source-review-v1.json'","RUNNER_REVIEW=C/'persistent-string-promotion-boundary-preparation-root-source-review-v2.json'"),("BINDING=E/'persistent-string-promotion-boundary-selection-v2/attempt01/boundary-bindings.draft.json'","BINDING=E/"+repr(binding_relative)),("BINDING_SHA='4b3d9b5975b47d3fd8fbdeda3875a2437f2a0de7cefe9fda94e4ce1c695d58a3'","BINDING_SHA="+repr(binding_sha)),('EXPECTED_FILES=2808;EXPECTED_BYTES=1321351301','EXPECTED_FILES='+str(count)+';EXPECTED_BYTES='+str(total))]
source=base.decode()
for before,after in changes:assert source.count(before)==1;source=source.replace(before,after)
changed_names={'SELF','ATTEMPT','REQUEST','RUNNER_REVIEW','BINDING','BINDING_SHA','EXPECTED_FILES','EXPECTED_BYTES'}
def stable(tree):
    return ast.dump(ast.Module(body=[n for n in tree.body if not(isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id in changed_names for t in n.targets))],type_ignores=[]),include_attributes=False)
before=ast.parse(base);after=ast.parse(source);assert stable(before)==stable(after)
functions=[n.name for n in before.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))]
outer=put(NEW/'prepare.py',source.encode())
put(NEW/'exact-source-dispatch-guard.py.txt',(OLD/'exact-source-dispatch-guard.py.txt').read_bytes())
request=json.loads((OLD/'root-request-template.json').read_bytes());assert len(request)==10
request['source']=outer;request['binding']={'path':binding_path,'sha256':binding_sha};request['runner_root_source_review']['path']=str(C/'persistent-string-promotion-boundary-preparation-root-source-review-v2.json')
save(NEW/'root-request-template.json',request)
command=json.loads((OLD/'command-template.json').read_bytes());assert len(command['argv'])==9 and command['argv'][8]is None
command['argv'][5]=outer['path'];command['argv'][6]=command['argv'][7]=outer['sha256'];command['root_request_path']=str(C/'persistent-string-promotion-boundary-preparation-root-disposition-v2.json')
save(NEW/'command-template.json',command)
terminal=json.loads((OLD/'terminal-collection-contract.json').read_bytes());terminal['collection_path']=str(E/'persistent-string-promotion-boundary-preparation-root-launch-v2/tool-terminal-collection.json');terminal['outcome_path']=str(E/'persistent-string-promotion-boundary-preparation-v2/outcome.json')
save(NEW/'terminal-collection-contract.json',terminal)
put(NEW/'prepare-delta.diff',''.join(difflib.unified_diff(base.decode().splitlines(True),source.splitlines(True),fromfile=str(OLD/'prepare.py'),tofile=outer['path'])).encode())
save(NEW/'conservation.json',{'schema':'persistent_string_promotion_boundary_preparation_source_conservation_v2','base':{'path':str(OLD/'prepare.py'),'sha256':OLD_SHA},'successor':outer,'changed_assignments':sorted(changed_names),'unchanged_functions':functions,'all_function_and_remaining_module_ASTs_identical':True,'DEST_materializer_review_caps_fullprepare_and_schemas_unchanged':True,'corrected_binding':{'path':binding_path,'sha256':binding_sha},'expected_input_count':count,'expected_input_bytes':total,'corrected_binding_bytes_read':False,'actual_bound_input_bytes_read':False,'actual_full_preparation_accepted':False,'proof_acceptance':False,'full_port_complete':False})
test=(OLD/'test-fictional.py').read_text();assert test.count('persistent-string-promotion-boundary-preparation-source-v1')==1;test=test.replace('persistent-string-promotion-boundary-preparation-source-v1','persistent-string-promotion-boundary-preparation-source-v2')
old_census='==(8192,256*2**20,2*2**30,2808,1321351301)';assert test.count(old_census)==1;test=test.replace(old_census,'==(8192,256*2**20,2*2**30,'+str(count)+','+str(total)+')')
test=test.replace("'persistent_string_promotion_boundary_preparation_fictional_checks_v1'","'persistent_string_promotion_boundary_preparation_fictional_checks_v2'")
put(NEW/'test-fictional.py',test.encode())
print(json.dumps({'source':outer,'unchanged_function_and_class_count':len(functions),'changed_assignment_count':len(changed_names),'corrected_binding':{'path':binding_path,'sha256':binding_sha},'expected_input_count':count,'expected_input_bytes':total,'corrected_binding_bytes_read':False,'actual_bound_input_bytes_read':False,'proof_acceptance':False,'full_port_complete':False}))
