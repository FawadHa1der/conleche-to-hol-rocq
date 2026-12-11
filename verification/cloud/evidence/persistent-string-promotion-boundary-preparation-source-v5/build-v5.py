"""Source-only constant successor; supplied census is never inferred from a seed.

No binding payload, runtime input or process/resource observation is opened.
"""
import argparse,ast,hashlib,json,pathlib,re
R=pathlib.Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-boundary-preparation-source-v5';OLD=E/'persistent-string-promotion-boundary-preparation-source-v4'
p=argparse.ArgumentParser();p.add_argument('--binding-sha256',required=True);p.add_argument('--input-count',required=True,type=int);p.add_argument('--input-bytes',required=True,type=int);p.add_argument('--materializer-root-review-sha256',required=True);a=p.parse_args()
for value in (a.binding_sha256,a.materializer_root_review_sha256):assert re.fullmatch('[0-9a-f]{64}',value)
assert a.materializer_root_review_sha256=='da66045b9ed8f9f6bfdba74a6b1875a5cac07ae8e55d6a8ac99caf88105aed72'
assert 0<a.input_count<=8192 and 0<a.input_bytes<=2*2**30
def raw(p,h):
 b=p.read_bytes();assert hashlib.sha256(b).hexdigest()==h,str(p);return b
def save(p,o):
 b=o if isinstance(o,bytes)else (json.dumps(o,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
 with p.open('xb')as f:f.write(b)
 return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest()}
def set_constants(s,values):
 tree=ast.parse(s);raw=s.encode();lines=raw.splitlines(keepends=True);offsets=[0]
 for line in lines:offsets.append(offsets[-1]+len(line))
 changes=[]
 for n in tree.body:
  if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id in values:
   changes.append((offsets[n.lineno-1]+n.col_offset,offsets[n.end_lineno-1]+n.end_col_offset,n.targets[0].id))
 assert len(changes)==len(values)and {name for _,_,name in changes}==set(values)
 for first,last,name in sorted(changes,reverse=True):raw=raw[:first]+(name+' = '+values[name]).encode()+raw[last:]
 result=raw.decode();selected=[n for n in ast.parse(result).body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id in values]
 assert len(selected)==len(values)and {n.targets[0].id for n in selected}==set(values)
 for n in selected:assert ast.dump(n.value,include_attributes=False)==ast.dump(ast.parse(values[n.targets[0].id],mode='eval').body,include_attributes=False)
 return result
source=raw(OLD/'prepare.py','9e3ba4dff3d903031a6b8a2bf262b5bea227fd302ec9391ee6d0aad7bbeb0ef0').decode()
values={
 'SELF':"E/'persistent-string-promotion-boundary-preparation-source-v5/prepare.py'",
 'ATTEMPT':"E/'persistent-string-promotion-boundary-preparation-v6'",
 'REQUEST':"C/'persistent-string-promotion-boundary-preparation-root-disposition-v6.json'",
 'RUNNER_REVIEW':"C/'persistent-string-promotion-boundary-preparation-root-source-review-v5.json'",
 'BINDING':"E/'persistent-string-promotion-boundary-selection-v6/boundary-bindings.draft.json'",'BINDING_SHA':repr(a.binding_sha256),
 'EXPECTED_FILES':repr(a.input_count),'EXPECTED_BYTES':repr(a.input_bytes)}
assert len(values)==8;new=set_constants(source,values)
before=ast.parse(source);after=ast.parse(new)
def definitions(t):return {n.name:ast.dump(n,include_attributes=False)for n in t.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
assert definitions(before)==definitions(after)and len(definitions(before))==25
def remainder(t):return [ast.dump(n,include_attributes=False)for n in t.body if not(isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id in values)]
assert remainder(before)==remainder(after)
src=save(H/'prepare.py',new.encode());request_path=str(C/'persistent-string-promotion-boundary-preparation-root-disposition-v6.json')
template=json.loads(raw(E/'persistent-string-promotion-boundary-preparation-template-correction-v4/command-template.json','0702dfb50ce9f1c8e29007f3a154d016de68f63b2efd65055926e9bded1c31f3'))
assert len(template['argv'])==9 and template['argv'][-1]is None
template['argv'][5]=src['path'];template['argv'][6]=src['sha256'];template['argv'][7]=src['sha256'];template['root_request_path']=request_path
assert template['argv'][5:8]==[src['path'],src['sha256'],src['sha256']]
command=save(H/'command-template.json',template)
contract=json.loads(raw(OLD/'terminal-collection-contract.json','b7dd5f9d73f3877d5432995b8cba9e0648c1eeabea8c46300a832b8685c29696'))
contract['collection_path']=str(E/'persistent-string-promotion-boundary-preparation-root-launch-v6/tool-terminal-collection.json')
contract['outcome_path']=str(E/'persistent-string-promotion-boundary-preparation-v6/outcome.json')
terminal=save(H/'terminal-collection-contract.json',contract)
request=json.loads(raw(OLD/'root-request-template.json','5d0f792e37ba0d6a56fb1b001bac29e656398911efa2b6b7f302ff16dad24ac0'))
request['source']=src;request['binding']={'path':str(E/'persistent-string-promotion-boundary-selection-v6/boundary-bindings.draft.json'),'sha256':a.binding_sha256}
request['materializer']={'path':str(E/'persistent-string-promotion-boundary-builder-source-v5/materialize_boundary.py'),'sha256':'43efb916bc0ecc66a704a8bf9ad2314df7a9eb0a8577308126f287f6c0e87037'}
request['materializer_root_source_review']={'path':str(C/'persistent-string-promotion-boundary-builder-root-source-review-v5.json'),'sha256':a.materializer_root_review_sha256}
request['runner_root_source_review']={'path':str(C/'persistent-string-promotion-boundary-preparation-root-source-review-v5.json'),'sha256':None}
assert request['issued_utc']is None
req=save(H/'root-request-template.json',request)
save(H/'conservation.json',{'schema':'persistent_string_promotion_capture_v5_source_conservation_v1','changed_assignments':list(values),
 'unchanged_functions_and_class':list(definitions(before)),'all_other_module_AST_unchanged':True,'binding_payload_or_runtime_inputs_opened':False,
 'actual_prepare_or_capture_executed':False,'proof_acceptance':False,'full_port_complete':False})
result={'schema':'persistent_string_promotion_capture_v5_source_generation_v1','source':src,'command_template':command,'terminal_contract':terminal,'root_request_template':req,
 'binding':request['binding'],'expected_input_count':a.input_count,'expected_input_bytes':a.input_bytes,'materializer':request['materializer'],
 'materializer_root_source_review':request['materializer_root_source_review'],'actual_prepare_or_capture_executed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
save(H/'source-generation.json',result);print(json.dumps(result,sort_keys=True))
