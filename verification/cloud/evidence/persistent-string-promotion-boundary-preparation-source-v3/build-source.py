"""Generate constant-only capture V3; never open the named binding or its leaves."""
import ast,difflib,hashlib,json,re,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
OLD=E/'persistent-string-promotion-boundary-preparation-source-v2';NEW=E/'persistent-string-promotion-boundary-preparation-source-v3'
OLD_SHA='abe2a23f09e92eaec8ee745ecf2c07c2040fde81b517ea5c5b389df86595149e'
MATERIALIZER_SHA='b8613cf43381e69ba0f5823055a0fdcdca0e9d2831ac9e7a1fd205c6c032bcd5'
def digest(raw):return hashlib.sha256(raw).hexdigest()
def put(p,raw):
 with p.open('xb') as f:f.write(raw)
 return {'path':str(p),'sha256':digest(raw)}
def save(p,v):return put(p,(json.dumps(v,sort_keys=True,indent=2)+'\n').encode())
old_manifest=(OLD/'manifest.json').read_bytes();assert digest(old_manifest)=='b7f85c75233704d1426ba4b188698a3a1133a57442abfcd8946754278ac3b292'
old_source_pins=json.loads(old_manifest)['checked_files']
def old_source(name):
 assert name in {'prepare.py','exact-source-dispatch-guard.py.txt','root-request-template.json','command-template.json','terminal-collection-contract.json','test-fictional.py'}
 p=OLD/name;raw=p.read_bytes();assert digest(raw)==old_source_pins[str(p)];return raw
assert len(sys.argv)==6,'fixed binding path SHA count bytes and V4 root clearance SHA required'
binding_path,binding_sha,count_text,bytes_text,review_sha=sys.argv[1:];count=int(count_text);total=int(bytes_text)
assert review_sha=='d657df551550ef62c3e70bd04081f4b465ae93f7394028297e53042bd76f3fec'
assert binding_path==str(E/'persistent-string-promotion-boundary-selection-v4/boundary-bindings.draft.json')
assert all(re.fullmatch('[0-9a-f]{64}',h) for h in (binding_sha,review_sha)) and 0<count<=8192 and 0<total<=2*2**30
base=old_source('prepare.py');assert digest(base)==OLD_SHA
changes=[
 ("SELF=E/'persistent-string-promotion-boundary-preparation-source-v2/prepare.py'","SELF=E/'persistent-string-promotion-boundary-preparation-source-v3/prepare.py'"),
 ("ATTEMPT=E/'persistent-string-promotion-boundary-preparation-v2'","ATTEMPT=E/'persistent-string-promotion-boundary-preparation-v3'"),
 ("DEST=E/'persistent-string-promotion-boundary-bindings-v8'","DEST=E/'persistent-string-promotion-boundary-bindings-v9'"),
 ("REQUEST=C/'persistent-string-promotion-boundary-preparation-root-disposition-v2.json'","REQUEST=C/'persistent-string-promotion-boundary-preparation-root-disposition-v3.json'"),
 ("RUNNER_REVIEW=C/'persistent-string-promotion-boundary-preparation-root-source-review-v2.json'","RUNNER_REVIEW=C/'persistent-string-promotion-boundary-preparation-root-source-review-v3.json'"),
 ("BINDING=E/'persistent-string-promotion-boundary-selection-v3/boundary-bindings.draft.json'","BINDING=E/'persistent-string-promotion-boundary-selection-v4/boundary-bindings.draft.json'"),
 ("BINDING_SHA='da391aa7efbc0951cfa1f022ed60fa5fda9884b92cf782917e6b97352a5e3655'","BINDING_SHA="+repr(binding_sha)),
 ("MATERIALIZER=E/'persistent-string-promotion-boundary-builder-source-v3/materialize_boundary.py'","MATERIALIZER=E/'persistent-string-promotion-boundary-builder-source-v4/materialize_boundary.py'"),
 ("MATERIALIZER_SHA='723bfaff98e69a26868b438e960b925df6a47ed51a9cb2a2d91befb5a963ab4f'","MATERIALIZER_SHA="+repr(MATERIALIZER_SHA)),
 ("MATERIALIZER_REVIEW=C/'persistent-string-promotion-boundary-builder-root-source-review-v3.json'","MATERIALIZER_REVIEW=C/'persistent-string-promotion-boundary-builder-root-source-review-v4.json'"),
 ("MATERIALIZER_REVIEW_SHA='a6435cd8cd4d2552de6d0a7116653e23bad7d2c99e54789df87211d86cec6cb5'","MATERIALIZER_REVIEW_SHA="+repr(review_sha)),
 ('EXPECTED_FILES=2833;EXPECTED_BYTES=1330047874','EXPECTED_FILES='+str(count)+';EXPECTED_BYTES='+str(total))]
source=base.decode()
for before,after in changes:assert source.count(before)==1;source=source.replace(before,after)
changed_names={'SELF','ATTEMPT','DEST','REQUEST','RUNNER_REVIEW','BINDING','BINDING_SHA','MATERIALIZER','MATERIALIZER_SHA','MATERIALIZER_REVIEW','MATERIALIZER_REVIEW_SHA','EXPECTED_FILES','EXPECTED_BYTES'}
def stable(tree):
 return ast.dump(ast.Module(body=[n for n in tree.body if not(isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id in changed_names for t in n.targets))],type_ignores=[]),include_attributes=False)
before=ast.parse(base);after=ast.parse(source);assert stable(before)==stable(after);compile(after,'<capture V3 source only>','exec')
definitions=[n.name for n in before.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))];assert len(definitions)==25
outer=put(NEW/'prepare.py',source.encode())
put(NEW/'exact-source-dispatch-guard.py.txt',old_source('exact-source-dispatch-guard.py.txt'))
request=json.loads(old_source('root-request-template.json'));assert len(request)==10
request['source']=outer;request['binding']={'path':binding_path,'sha256':binding_sha}
request['materializer']={'path':str(E/'persistent-string-promotion-boundary-builder-source-v4/materialize_boundary.py'),'sha256':MATERIALIZER_SHA}
request['materializer_root_source_review']={'path':str(C/'persistent-string-promotion-boundary-builder-root-source-review-v4.json'),'sha256':review_sha}
request['runner_root_source_review']['path']=str(C/'persistent-string-promotion-boundary-preparation-root-source-review-v3.json')
save(NEW/'root-request-template.json',request)
command=json.loads(old_source('command-template.json'));assert len(command['argv'])==9 and command['argv'][8] is None
command['argv'][5]=outer['path'];command['argv'][6]=command['argv'][7]=outer['sha256'];command['root_request_path']=str(C/'persistent-string-promotion-boundary-preparation-root-disposition-v3.json')
save(NEW/'command-template.json',command)
terminal=json.loads(old_source('terminal-collection-contract.json'))
terminal['collection_path']=str(E/'persistent-string-promotion-boundary-preparation-root-launch-v3/tool-terminal-collection.json')
terminal['outcome_path']=str(E/'persistent-string-promotion-boundary-preparation-v3/outcome.json')
save(NEW/'terminal-collection-contract.json',terminal)
put(NEW/'prepare-delta.diff',''.join(difflib.unified_diff(base.decode().splitlines(True),source.splitlines(True),fromfile=str(OLD/'prepare.py'),tofile=outer['path'])).encode())
save(NEW/'conservation.json',{'schema':'persistent_string_promotion_boundary_preparation_source_conservation_v3',
 'base':{'path':str(OLD/'prepare.py'),'sha256':OLD_SHA},'successor':outer,'changed_assignments':sorted(changed_names),
 'unchanged_functions_and_classes':definitions,'all_definitions_and_remaining_module_ASTs_identical':True,
 'caps_fullprepare_two_passes_final_identities_schemas_unchanged':True,'output_generation':'persistent-string-promotion-boundary-bindings-v9',
 'binding':{'path':binding_path,'sha256':binding_sha},'expected_input_count':count,'expected_input_bytes':total,
 'materializer':request['materializer'],'materializer_root_source_review':request['materializer_root_source_review'],
 'binding_bytes_read':False,'actual_bound_input_bytes_read':False,'actual_full_preparation_accepted':False,'proof_acceptance':False,'full_port_complete':False})
test=old_source('test-fictional.py').decode();assert test.count('persistent-string-promotion-boundary-preparation-source-v2')==1
test=test.replace('persistent-string-promotion-boundary-preparation-source-v2','persistent-string-promotion-boundary-preparation-source-v3')
old_census='==(8192,256*2**20,2*2**30,2833,1330047874)';assert test.count(old_census)==1
test=test.replace(old_census,'==(8192,256*2**20,2*2**30,'+str(count)+','+str(total)+')')
test=test.replace("'persistent_string_promotion_boundary_preparation_fictional_checks_v2'","'persistent_string_promotion_boundary_preparation_fictional_checks_v3'")
put(NEW/'test-fictional.py',test.encode())
print(json.dumps({'source':outer,'unchanged_definition_count':25,'changed_assignment_count':13,
 'binding':{'path':binding_path,'sha256':binding_sha},'materializer':request['materializer'],
 'materializer_root_source_review':request['materializer_root_source_review'],
 'expected_input_count':count,'expected_input_bytes':total,'binding_bytes_read':False,'actual_bound_input_bytes_read':False,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
