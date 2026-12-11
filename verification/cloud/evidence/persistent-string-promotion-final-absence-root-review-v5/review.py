"""Root collector source review; no scanner, activation, or production function call."""
import ast, datetime, hashlib, json, stat, sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';P='persistent-string-promotion-';H=E/(P+'final-absence-source-v5');pins={}
def raw(p,h=None):
 p=Path(p);s=p.lstat();assert p.is_relative_to(C)and p.resolve()==p and stat.S_ISREG(s.st_mode)and s.st_nlink==1 and s.st_size<=16*2**20
 b=p.read_bytes();d=hashlib.sha256(b).hexdigest();assert h is None or d==h,p;pins[str(p)]=d;return b
def doc(p,h=None):return json.loads(raw(p,h))
def ref(p):return {'path':str(p),'sha256':pins[str(p)]}
assert len(sys.argv)==2 and len(sys.argv[1])==64
peerpath=C/(P+'final-absence-independent-source-review-v5.json');peer=doc(peerpath,sys.argv[1]);assert peer['source_review_passed']is True and peer['blocking_findings']==[]
for p,h in peer['checked_files'].items():raw(p,h)
manifest=doc(H/'manifest.json','f5265789777eb578b4b896039a3760ae6353f9da45299657e41b390977bb1b67')
for p,h in manifest['checked_files'].items():raw(p,h)
doc(H/'freeze.json','d5160dfe76e30b4078e16f25ee9a532690ad690200c4c76a1783c522a27418b4')
old=raw(E/(P+'final-absence-source-v4/collector.py'),'cecf77a5c19514a657fbd269d818f19d56fd7393510bebd78595c3dc68541b20').decode()
new=raw(H/'collector.py','ac781ea80976f633c626eb8e9371ef618e73bf634cb5a9cc926ad2221f6f8ae4').decode()
expected={'SELF':"E/'persistent-string-promotion-final-absence-source-v5/collector.py'",'OUT':"E/'persistent-string-promotion-final-absence-v6'",'ACTIVATION':"C/'persistent-string-promotion-final-absence-root-disposition-v6.json'",'ROOT_REVIEW':"C/'persistent-string-promotion-final-absence-root-source-review-v5.json'",'PREPARED':"E/'persistent-string-promotion-boundary-bindings-v6/preparation-result.json'",'HISTORY':"E/'persistent-string-promotion-boundary-bindings-v6/post-disposition-history.json'"}
def project(source):
 tree=ast.parse(source);rest=[];chosen={}
 for n in tree.body:
  if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id in expected:chosen[n.targets[0].id]=n.value
  elif isinstance(n,ast.FunctionDef)and n.name=='validate_prepared':pass
  else:rest.append(ast.dump(n))
 assert set(chosen)==set(expected);return chosen,rest
og,orest=project(old);ng,nrest=project(new);assert orest==nrest
for k,v in expected.items():assert ast.dump(ng[k])==ast.dump(ast.parse(v,mode='eval').body)
def defs(source):return {n.name:ast.get_source_segment(source,n)for n in ast.parse(source).body if isinstance(n,ast.FunctionDef)}
od,nd=defs(old),defs(new);assert len(od)==len(nd)==10 and [n for n in od if od[n]!=nd[n]]==['validate_prepared']
changed=od['validate_prepared']
for a,b in [('[35992,46479,72360,87689]','[35992,46479,64642,72360,73700,87689]'),('len(leaders)==351','len(leaders)==467'),('len(pids)==33','len(pids)==42')]:
 assert changed.count(a)==1;changed=changed.replace(a,b)
assert changed==nd['validate_prepared']
assignments=[n for n in ast.parse(new).body if isinstance(n,ast.Assign)]
scope={'Path':Path};exec(compile(ast.Module(body=assignments,type_ignores=[]),'<source constants only>','exec'),scope)
for p,h in scope['SOURCE_PINS'].items():raw(p,h)
command=doc(H/'command-template.json','f7fcaff45f34b2ca5c5e5a6e1800ed0d3002afaf4e82824c971177c297ca285e')
argv=command['argv'];assert len(argv)==9 and argv[5]==str(H/'collector.py')and argv[6]==argv[7]==pins[str(H/'collector.py')]and argv[-1]is None
assert hashlib.sha256(argv[4].encode()).hexdigest()=='3a849524ca01835662229b06f66dd545f70bba0bdf99bf752fcf912083aad694'
contract=E/(P+'boundary-preparation-acceptance-contract-v7.json');doc(contract,'f283b7bcb1758d04bdf91f05b6483842cce416a0492d85058abd04c99a2b4e0c')
raw(Path(__file__).resolve())
result={'schema':'persistent_string_promotion_final_absence_root_source_review_v5','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source':ref(H/'collector.py'),'independent_source_review':ref(peerpath),'source_review_passed':True,'blocking_findings':[],'checked_files':dict(sorted(pins.items())),'changed_assignments':sorted(expected),'changed_existing_definitions':['validate_prepared'],'only_three_history_census_literals_changed':True,'other_existing_definitions_unchanged':True,'exact_loader_to_main_source_hash_handoff_verified':True,'current_acceptance_contract':ref(contract),'old_acceptance_contract_is_historical':True,'actual_gate_issued':False,'actual_process_scan_performed':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
out=C/(P+'final-absence-root-source-review-v5.json');b=(json.dumps(result,indent=2,sort_keys=True)+'\n').encode();out.open('xb').write(b);print(json.dumps({'review':str(out),'sha256':hashlib.sha256(b).hexdigest(),'checked_files':len(pins),'full_port_complete':False}))
