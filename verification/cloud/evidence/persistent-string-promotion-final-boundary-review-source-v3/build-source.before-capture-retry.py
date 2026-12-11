"""Additive source-only driver successor; source clearances must be supplied first."""
import ast,difflib,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-final-boundary-review-source-v3';OLD=E/'persistent-string-promotion-final-boundary-review-source-v2'
def sha(b):return hashlib.sha256(b).hexdigest()
def enc(v):return (json.dumps(v,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
def put(p,b):
 with p.open('xb')as f:f.write(b)
 return {'path':str(p),'sha256':sha(b)}
def record(p,v):return put(p,enc(v))
def key(n):return ast.dump(n,include_attributes=False)
def assign(n):return n.targets[0].id if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)else None
def rewrite(raw,changes):
 offsets=[0]
 for line in raw.splitlines(keepends=True):offsets.append(offsets[-1]+len(line))
 found={k:[]for k in changes};edits=[]
 for n in ast.parse(raw).body:
  k=assign(n)
  if k in found:
   found[k].append(n);edits.append((offsets[n.lineno-1]+n.col_offset,offsets[n.end_lineno-1]+n.end_col_offset,(k+'='+changes[k]).encode()))
 assert all(len(v)==1 for v in found.values())
 for a,b,v in sorted(edits,reverse=True):raw=raw[:a]+v+raw[b:]
 nodes={k:[]for k in changes}
 for n in ast.parse(raw).body:
  if assign(n)in nodes:nodes[assign(n)].append(n)
 for k,ns in nodes.items():assert len(ns)==1 and key(ns[0].value)==key(ast.parse(changes[k],mode='eval').body),k
 return raw
config=json.loads((H/'source-clearances.json').read_bytes())
assert set(config)=={'collector','capture','writer'}
expected={'collector':C/'persistent-string-promotion-final-absence-root-source-review-v4.json','capture':C/'persistent-string-promotion-boundary-preparation-root-source-review-v4.json','writer':C/'persistent-string-promotion-gate-materialization-root-source-review-v2.json'}
clearances={}
for k,p in expected.items():
 ref=config[k];assert set(ref)=={'path','sha256'}and ref['path']==str(p)and len(ref['sha256'])==64
 raw=p.read_bytes();assert sha(raw)==ref['sha256'];value=json.loads(raw)
 assert value['issuer']=='root'and value['source_review_passed']is True and value['blocking_findings']==[] and value['proof_acceptance']is False and value['full_port_complete']is False
 clearances[k]=value
source=OLD/'review.py';raw=source.read_bytes();assert sha(raw)=='af9593df5b1547000274bf5c8b481048f6bb320c33153d78691761b616ee3f1b'
sources={
 'outer':(E/'hol-remaining100-success-portable-outer-source-v2/launcher.py','cb31fb0263a0e8b24e2d5c65227a7de9fbbfea5a42636210b41889c73c829780'),
 'capture':(E/'persistent-string-promotion-final-boundary-review-source-v1/canonical_capture.py','c2554ee9dc33e1b367f7f2820c0a5ce18e638a730c4076b2c9e657147119a5eb'),
 'builder':(E/'persistent-string-promotion-boundary-builder-source-v5/materialize_boundary.py','43efb916bc0ecc66a704a8bf9ad2314df7a9eb0a8577308126f287f6c0e87037'),
 'post':(E/'hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py','35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3'),
 'collector':(E/'persistent-string-promotion-final-absence-source-v4/collector.py','cecf77a5c19514a657fbd269d818f19d56fd7393510bebd78595c3dc68541b20'),
 'scan_template':(E/'persistent-string-promotion-final-absence-source-v4/command-template.json','735fec1aaa29ec4b9671650577a9151a67652931c3706b7f127239c1966fd8bb'),
 'preparation':(E/'persistent-string-promotion-boundary-preparation-source-v4/prepare.py','9e3ba4dff3d903031a6b8a2bf262b5bea227fd302ec9391ee6d0aad7bbeb0ef0'),
 'preparation_template':(E/'persistent-string-promotion-boundary-preparation-template-correction-v4/command-template.json','0702dfb50ce9f1c8e29007f3a154d016de68f63b2efd65055926e9bded1c31f3'),
 'preparation_contract':(E/'persistent-string-promotion-boundary-preparation-source-v4/terminal-collection-contract.json','b7dd5f9d73f3877d5432995b8cba9e0648c1eeabea8c46300a832b8685c29696'),
 'preparation_acceptance_contract':(E/'persistent-string-promotion-boundary-preparation-acceptance-contract-v5.json','bbb4da61db607cd8ab762bf3ba01bdfdaafb7d57de108ba237a45c56507c56d6'),
 'preparation_clarification':(E/'persistent-string-promotion-boundary-preparation-source-clarification-v1.json','f16935c5e1c4d0d365116e60874370fa9d10f1d7b3d3c19e4beaa2ec0ec75b7f')}
for p,d in sources.values():assert sha(p.read_bytes())==d
assert clearances['capture']['command_template']=={'path':str(sources['preparation_template'][0]),'sha256':sources['preparation_template'][1]}
controls={str(C/'persistent-string-promotion-boundary-builder-root-source-review-v5.json'):'da66045b9ed8f9f6bfdba74a6b1875a5cac07ae8e55d6a8ac99caf88105aed72',config['collector']['path']:config['collector']['sha256'],str(C/'persistent-string-promotion-boundary-preparation-failure-root-disposition-v1.json'):'bfedf2af899c9d79dc4b191d7ef55a047ada027b71b98bf22caa7702b39130b4',str(C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v1.json'):'dc76e7eabb2e5d3db4bfa6b3785992f388366ebdb96f297dd9fbfb4031a53e80'}
changes={'HERE':"E/'persistent-string-promotion-final-boundary-review-source-v3'",'CAPSULE':"C/'persistent-string-promotion-final-boundary-review-root-capsule-v5.json'",'ROOT_REVIEW':"C/'persistent-string-promotion-final-boundary-review-root-source-review-v3.json'",'OUT':"E/'persistent-string-promotion-final-boundary-review-v5'",'GATE':"E/'persistent-string-promotion-boundary-bindings-v5/root-one-shot-gate.json'",'SOURCES':'{'+',\n'.join(repr(k)+':(Path('+repr(str(p))+'),'+repr(d)+')'for k,(p,d)in sources.items())+'}','REQUIRED_CONTROL_PINS':repr(controls),'ROOT_PREPARATION_ACCEPTANCE':"C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v5.json'"}
out=rewrite(raw,changes);a=ast.parse(raw);b=ast.parse(out)
defs=lambda t:{n.name:key(n)for n in t.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
assert defs(a)==defs(b)and len(defs(a))==22
assert [key(n)for n in a.body if assign(n)not in changes]==[key(n)for n in b.body if assign(n)not in changes]
ref=put(H/'review.py',out)
cons=record(H/'conservation.json',{'changed_assignments':sorted(changes),'unchanged_definitions':sorted(defs(a)),'other_module_AST_identical':True,'actual_runtime_operation':False,'proof_acceptance':False,'full_port_complete':False})
put(H/'driver-delta.diff',''.join(difflib.unified_diff(raw.decode().splitlines(True),out.decode().splitlines(True),fromfile=str(source),tofile=ref['path'])).encode())
mapping={str(source):ref['path'],sha(raw):ref['sha256'],str(C/'persistent-string-promotion-final-boundary-review-root-capsule-v2.json'):str(C/'persistent-string-promotion-final-boundary-review-root-capsule-v5.json'),str(C/'persistent-string-promotion-final-boundary-review-root-source-review-v2.json'):str(C/'persistent-string-promotion-final-boundary-review-root-source-review-v3.json'),str(E/'persistent-string-promotion-boundary-selection-v4/boundary-bindings.draft.json'):str(E/'persistent-string-promotion-boundary-selection-v5/boundary-bindings.draft.json'),'f77f22a5a8704e08cb94147db6ff266827e0956edeef939d654d55c0e98dd284':'6d61028a536f0d37b55debaeea0c9010c6ee31fc03ab6e63940eca89ee80db58'}
for old,new in [('persistent-string-promotion-boundary-bindings-v9','persistent-string-promotion-boundary-bindings-v5'),('persistent-string-promotion-boundary-preparation-root-launch-v3','persistent-string-promotion-boundary-preparation-root-launch-v5'),('persistent-string-promotion-boundary-preparation-v3','persistent-string-promotion-boundary-preparation-v5'),('persistent-string-promotion-final-absence-root-launch-v2','persistent-string-promotion-final-absence-root-launch-v5'),('persistent-string-promotion-final-absence-v2','persistent-string-promotion-final-absence-v5'),('persistent-string-promotion-final-boundary-review-root-launch-v1','persistent-string-promotion-final-boundary-review-root-launch-v5'),('persistent-string-promotion-final-boundary-review-v1','persistent-string-promotion-final-boundary-review-v5')]:
 for name in ['preparation-result.json','post-disposition-history.json','tool-terminal-collection.json','outcome.json','root-one-shot-absence.json','raw-scan.json','independent-final-boundary-review.json']:mapping[str(E/old/name)]=str(E/new/name)
mapping[str(C/'persistent-string-promotion-final-absence-root-disposition-v3.json')]=str(C/'persistent-string-promotion-final-absence-root-disposition-v5.json')
def visit(v):
 if type(v)is str:return mapping.get(v,v)
 if type(v)is list:return [visit(x)for x in v]
 if type(v)is dict:return {mapping.get(k,k):visit(x)for k,x in v.items()}
 return v
templates={n:record(H/n,visit(json.loads((OLD/n).read_bytes())))for n in ('command-template.json','capsule-template.json','terminal-collection-contract.json')}
writer=E/'persistent-string-promotion-gate-materialization-source-v2';writer_generation=json.loads((writer/'source-generation.json').read_bytes())
writer_fixed={writer_generation['source']['path']:writer_generation['source']['sha256'],**{v['path']:v['sha256']for v in writer_generation['templates'].values()},config['writer']['path']:config['writer']['sha256']}
for p,d in writer_fixed.items():assert sha(Path(p).read_bytes())==d
wr=clearances['writer']['checked_files'];assert type(wr)is dict
closure=record(H/'writer-closure-requirements.json',{'schema':'persistent_string_promotion_final_boundary_review_writer_closure_requirements_v1','source_only':True,'required_writer_root_source_review':config['writer'],'required_writer_root_source_review_path':config['writer']['path'],'required_writer_root_source_review_sha256':config['writer']['sha256'],'fixed_source_control_pins':writer_fixed,'required_writer_root_checked_files':wr,'root_source_context_entries':len(wr),'source_context_entries_rehashed':0,'root_driver_source_clearance_obligation':'Include every fixed writer descriptor, the writer root review, and its entire checked_files map in the driver root source clearance before capsule freeze. This source author binds the root-authenticated map without following its referenced runtime controls.','runtime_enforcement':'Unchanged source_clearance requires every driver root checked_files entry in capsule.input_refs; writer requires own source and root review before adding only peer report.','cycle_boundary':'Writer request, issuance, gate, external terminal acceptance and peer observations/outcome/tool collection remain outside the map.','actual_records_read':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
contract=visit(json.loads((OLD/'CONTRACT.json').read_bytes()))
contract.update(schema='persistent_string_promotion_final_boundary_review_source_contract_v3',source=ref,command_template=templates['command-template.json'],capsule_template=templates['capsule-template.json'],terminal_contract=templates['terminal-collection-contract.json'],writer_closure_requirements=closure,writer_root_source_clearance=config['writer'],writer_root_source_context_count=len(wr),writer_source_context_entries_rehashed=0,fixed_source_dependencies={str(p):d for p,d in sources.values()},fixed_capture_source_census={'input_files':4282,'input_bytes_per_pass':1432216344,'scope':'Reviewed source constants only; no actual input observation by source author.'},source_control_pins_rehashed_without_reference_map_dereference={**{v['path']:v['sha256']for v in config.values()},str(C/'persistent-string-promotion-boundary-builder-root-source-review-v5.json'):controls[str(C/'persistent-string-promotion-boundary-builder-root-source-review-v5.json')]},verification_scope='All22 definitions and every module AST node outside8 generation/source assignments are identical to actually executed sourceV2. Inherited fictional protocols/lifecycle cases and independent narrow review are source evidence only, not an actual full boundary claim.')
contract['future_actual_acceptance'].update(path=str(C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v5.json'),source_contract={'path':str(sources['preparation_acceptance_contract'][0]),'sha256':sources['preparation_acceptance_contract'][1]})
contract['input_topology'][2]='Every original preparation input remains present. Only binding.input_refs expands; full reviewed V5 prepare must return identical13 other fields, exact history and complete leader/control/session vectors.'
contract['validation_chain'][0]='Exact actual preparation V4 full11 terminal against corrected nine-argument template0702, successful20-field outcome and all9 artifacts, full4282-leaf source census and both complete root journals/identities.'
contract['validation_chain'][2]='Full reviewed V5 prepare with independently retained buffers and expanded input_refs, including V10 historical-source provenance, the exact shared alias closure and all prior production predicates.'
contract['validation_chain'][3]='Exact collector V4 full11 terminal, prepared result, activation, raw7 scan and13 projection; complete351/33 vectors and four actual positive sessions, strict row parsing and unchanged recovery/V6 absence predicates. Null-session command remains in complete history.'
record(H/'CONTRACT.json',contract)
generation=record(H/'source-generation.json',{'schema':'persistent_string_promotion_final_boundary_review_source_generation_v3','source':ref,'predecessor':{'path':str(source),'sha256':sha(raw)},'templates':templates,'conservation':cons,'source_clearances':config,'actual_record_reads_or_operations':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'source':ref,'generation':generation,'templates':templates,'unchanged_definitions':22},sort_keys=True))
