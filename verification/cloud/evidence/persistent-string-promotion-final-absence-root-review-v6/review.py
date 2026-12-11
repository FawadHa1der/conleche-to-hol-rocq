"""Root collector source review; no scanner, activation, or production function call."""
import ast, datetime, hashlib, json, stat, sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';P='persistent-string-promotion-';H=E/(P+'final-absence-source-v6');pins={}
def raw(p,h=None):
 p=Path(p);s=p.lstat();assert p.is_relative_to(C)and p.resolve()==p and stat.S_ISREG(s.st_mode)and s.st_nlink==1 and s.st_size<=16*2**20
 b=p.read_bytes();d=hashlib.sha256(b).hexdigest();assert h is None or d==h,p;pins[str(p)]=d;return b
def doc(p,h=None):return json.loads(raw(p,h))
def ref(p):return {'path':str(p),'sha256':pins[str(p)]}
assert sys.flags.isolated and sys.dont_write_bytecode and sys.flags.optimize==0
assert len(sys.argv)==2 and len(sys.argv[1])==64
peerpath=C/(P+'final-absence-independent-source-review-v6.json');peer=doc(peerpath,sys.argv[1]);assert peer['source_review_passed']is True and peer['blocking_findings']==[]
for p,h in peer['checked_files'].items():raw(p,h)
manifest=doc(H/'manifest.json','59a87d595d2d780d6ad37fdc9a15dfa2bb442a56cac011bc8956d9021fa6770b')
for p,h in manifest['checked_files'].items():raw(p,h)
doc(H/'freeze.json','5729baf7237bd5752894f5e751c4ba22fd2291af87991c60bab12fe032ef0c30')
old=raw(E/(P+'final-absence-source-v5/collector.py'),'ac781ea80976f633c626eb8e9371ef618e73bf634cb5a9cc926ad2221f6f8ae4').decode()
new=raw(H/'collector.py','39ac29853c0eb91635a20469e5d3fb5fa03f35917bd2eb037ab5ae770c5a8266').decode()
expected={'SELF':"E/'persistent-string-promotion-final-absence-source-v6/collector.py'",'OUT':"E/'persistent-string-promotion-final-absence-v7'",'ACTIVATION':"C/'persistent-string-promotion-final-absence-root-disposition-v7.json'",'ROOT_REVIEW':"C/'persistent-string-promotion-final-absence-root-source-review-v6.json'",'PREPARED':"E/'persistent-string-promotion-boundary-bindings-v7/preparation-result.json'",'HISTORY':"E/'persistent-string-promotion-boundary-bindings-v7/post-disposition-history.json'"}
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
for a,b in [('[35992,46479,64642,72360,73700,87689]','[20696,35992,42707,46293,46479,64642,70628,72360,73700,87689]'),('len(leaders)==467','len(leaders)==585'),('len(pids)==42','len(pids)==59')]:
 assert changed.count(a)==1;changed=changed.replace(a,b)
assert changed==nd['validate_prepared']
assignments=[n for n in ast.parse(new).body if isinstance(n,ast.Assign)]
scope={'Path':Path};exec(compile(ast.Module(body=assignments,type_ignores=[]),'<source constants only>','exec'),scope)
for p,h in scope['SOURCE_PINS'].items():raw(p,h)
command=doc(H/'command-template.json','e5c7ba843329f498362bd815e9686ddd4cdb8816b469b84c5f5644c75d88182c')
argv=command['argv'];assert len(argv)==9 and argv[5]==str(H/'collector.py')and argv[6]==argv[7]==pins[str(H/'collector.py')]and argv[-1]is None
assert hashlib.sha256(argv[4].encode()).hexdigest()=='3a849524ca01835662229b06f66dd545f70bba0bdf99bf752fcf912083aad694'
contract=E/(P+'boundary-preparation-acceptance-contract-v9.json');doc(contract,'c1ee8589d378819348a9ef8636e57e041a3674981dcb237ee54c0b80541fb231')
raw(Path(__file__).resolve())
result={'schema':'persistent_string_promotion_final_absence_root_source_review_v6','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source':ref(H/'collector.py'),'independent_source_review':ref(peerpath),'source_review_passed':True,'blocking_findings':[],'checked_files':dict(sorted(pins.items())),'changed_assignments':sorted(expected),'changed_existing_definitions':['validate_prepared'],'only_three_history_census_literals_changed':True,'other_existing_definitions_unchanged':True,'exact_loader_to_main_source_hash_handoff_verified':True,'current_acceptance_contract':ref(contract),'old_acceptance_contract_is_historical':True,'actual_gate_issued':False,'actual_process_scan_performed':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
out=C/(P+'final-absence-root-source-review-v6.json');b=(json.dumps(result,indent=2,sort_keys=True)+'\n').encode();out.open('xb').write(b);print(json.dumps({'review':str(out),'sha256':hashlib.sha256(b).hexdigest(),'checked_files':len(pins),'full_port_complete':False}))
