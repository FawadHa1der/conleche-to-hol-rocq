"""Emit only an additive retry writer source and inert templates; never execute targets."""
import ast,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
OLD=E/'persistent-string-promotion-gate-materialization-source-v4'
HERE=E/'persistent-string-promotion-gate-materialization-source-v5'
SOURCE_SHA='0084dae03b1b637a6c36526914ae8d05772c0ea76acb207ff4ff1e21e517e546'
REPLACEMENTS={
 'SELF':str(HERE/'materialize.py'),
 'ATTEMPT':str(E/'persistent-string-promotion-gate-materialization-v8'),
 'REQUEST':str(C/'persistent-string-promotion-gate-materialization-root-request-v8.json'),
 'ROOT_REVIEW':str(C/'persistent-string-promotion-gate-materialization-root-source-review-v5.json'),
 'CAPSULE':str(C/'persistent-string-promotion-final-boundary-review-root-capsule-v8.json'),
 'REPORT':str(E/'persistent-string-promotion-final-boundary-review-v8/independent-final-boundary-review.json'),
 'BOUNDARY_ACCEPTANCE':str(C/'persistent-string-promotion-final-boundary-review-root-actual-acceptance-v8.json'),
 'BOUNDARY_COLLECTION':str(E/'persistent-string-promotion-final-boundary-review-root-launch-v8/tool-terminal-collection.json')}
checked={}
def digest(raw):return hashlib.sha256(raw).hexdigest()
def read(p,d):
 raw=p.read_bytes();assert digest(raw)==d,(p,digest(raw),d);checked[str(p)]=d;return raw
def encode(v):return (json.dumps(v,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
def save(p,raw):
 with p.open('xb')as f:f.write(raw)
 return {'path':str(p),'sha256':digest(raw)}
def render(raw):
 assert digest(raw)==SOURCE_SHA
 source=raw.decode();tree=ast.parse(source);edits=[]
 for n in tree.body:
  if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id in REPLACEMENTS:
   key=n.targets[0].id;old=ast.get_source_segment(source,n);assert isinstance(n.value,ast.Call)and isinstance(n.value.func,ast.Name)and n.value.func.id=='Path'
   new=key+'=Path('+repr(REPLACEMENTS[key])+')';assert source.count(old)==1;edits.append((key,old,new))
 assert {k for k,_,_ in edits}==set(REPLACEMENTS)and len(edits)==8
 result=source
 for _,old,new in edits:result=result.replace(old,new)
 inverse=result
 for _,old,new in reversed(edits):inverse=inverse.replace(new,old)
 assert inverse==source
 before={n.name:ast.get_source_segment(source,n)for n in tree.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
 after={n.name:ast.get_source_segment(result,n)for n in ast.parse(result).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
 assert before==after and len(before)==32
 return result.encode(),{'changed_module_assignments':[k for k,_,_ in edits],'unchanged_definitions':sorted(before),'all32_definitions_byte_identical':True,'exact_inverse_full_source_bytes':True}
def main():
 raw=read(OLD/'materialize.py',SOURCE_SHA);new,conservation=render(raw);newsha=digest(new)
 refusalpath=C/'persistent-string-promotion-final-boundary-v7-root-refusal-disposition-v1.json'
 refusal=json.loads(read(refusalpath,'f7d1b81f79f473fa73b14262b873c6b5c0a1954af84c570ef2889681c1ca06b0'))
 assert len(refusal['checked_files'])==24
 assert refusal['failure_before_output_generation_and_full_input_capture']is True and refusal['compiler_or_gate_started']is False and refusal['prior_root_review_not_authority_for_retry']is True
 for p,d in refusal['checked_files'].items():read(Path(p),d)
 for p,d in [
 (OLD/'manifest.json','7f3a53720976520772bd6a34b83f783edc702a40f5063f758ae60831b412500a'),
 (OLD/'freeze.json','dca6c7bac571a2fe26afca87087b68ef010055200e459b2a15771384c7d3d095'),
 (C/'persistent-string-promotion-gate-materialization-root-source-review-v4.json','77fa577f7faf91b25215a5a897f5cc7dd82e15392caf75a16920d437c177d8fa'),
 (C/'persistent-string-promotion-gate-materialization-independent-source-review-v4.json','2caafaca145574ec2d40b1b7b0113e6a80709c1f69712d4d2ae55e8999f754d5'),
 (C/'persistent-string-promotion-boundary-builder-root-source-review-v7.json','054d13424e98471c11ba4c73a3cd4b3f4d17ace1e062a6703d33b63bd781daf0'),
 (C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v7.json','a2634904ebae164578a9bda4dcc2e1233d8fae5b1c33dc98ade8ba56fdcc5db1')]:read(p,d)
 templates={}
 for name,d in [('command-template.json','703b2a40e11be1febab1d9e66078339209122d2ab098375e90162d15c131a603'),('terminal-collection-contract.json','a2a1deb4dc1122d01078d62d9c5ce2e54a655e4262ea91bcdde0ccfa397f7088'),('root-request-template.json','43580c65ed0380f72aa769e4ccf51119d1c524cf9c3538cef2773d49eb4a661e')]:
  templates[name]=json.loads(read(OLD/name,d))
 command=templates['command-template.json'];assert command['argv'][5:8]==[str(OLD/'materialize.py'),SOURCE_SHA,SOURCE_SHA]and command['argv'][-1]is None
 command['argv'][5:8]=[REPLACEMENTS['SELF'],newsha,newsha];command['root_request_path']=REPLACEMENTS['REQUEST']
 terminal=templates['terminal-collection-contract.json']
 terminal['collection_path']=str(E/'persistent-string-promotion-gate-materialization-root-launch-v8/tool-terminal-collection.json')
 terminal['outcome_path']=str(E/'persistent-string-promotion-gate-materialization-v8/outcome.json')
 request=templates['root-request-template.json'];request['source']={'path':REPLACEMENTS['SELF'],'sha256':newsha}
 guard=read(OLD/'guard-command-template.json','c2f3f443a146087d39b34ee2dcc17a02c48c9fc30921effd36815870c885ed42')
 sources={'materialize.py':save(HERE/'materialize.py',new)}
 for name,value in templates.items():sources[name]=save(HERE/name,encode(value))
 sources['guard-command-template.json']=save(HERE/'guard-command-template.json',guard)
 ctx={'schema':'persistent_string_promotion_gate_materialization_source_context_v5','baseline':{'path':str(OLD/'materialize.py'),'sha256':SOURCE_SHA},'refusal_disposition':{'path':str(refusalpath),'sha256':checked[str(refusalpath)]},'all24_refusal_checked_files_authenticated':dict(sorted(refusal['checked_files'].items())),'checked_files':dict(sorted(checked.items())),'source_conservation':conservation,'unchanged_operational_dependencies':{'materializer':'428479310665bb196248277517a1f689094603b645132fd2056188c3db226f2d','materializer_root_review':'054d13424e98471c11ba4c73a3cd4b3f4d17ace1e062a6703d33b63bd781daf0','actual_preparation_acceptance':'a2634904ebae164578a9bda4dcc2e1233d8fae5b1c33dc98ade8ba56fdcc5db1','guard_command_template':'c2f3f443a146087d39b34ee2dcc17a02c48c9fc30921effd36815870c885ed42'},'future_boundary_and_writer_reviews_pending':True,'driver_root_dependency_added':False,'actual_gate_writer_run':False,'actual_boundary_review_run':False,'payload_map_dereferenced':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
 context=save(HERE/'source-context.json',encode(ctx))
 result={'schema':'persistent_string_promotion_gate_materialization_source_generation_v5','sources':sources,'context':context,'source_conservation':conservation,'operational_entrypoints_executed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
 save(HERE/'source-generation.json',encode(result));print(json.dumps(result,sort_keys=True))
if __name__=='__main__':main()

