"""Source-only B1 freeze; no native/proc/proof tools or locks."""
import copy,hashlib,importlib.util,json,os,re,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence/name-promotion-interner-memo-f8b1-source-v1';N='AguaLArenaNamePromotionInternerMemo'
def guard(event,args):
 if event in ('subprocess.Popen','os.system','os.fork','fcntl.flock'):raise RuntimeError('proof/process/lock forbidden')
 if event=='open'and isinstance(args[0],(str,bytes))and os.fsdecode(args[0]).startswith(('/workspace/.proof-native','/workspace/.proof-linux','/proc/')):raise RuntimeError('live artifact/tool/proc read forbidden')
sys.addaudithook(guard)
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def read(p):return json.loads(p.read_text())
def write(p,v):
 with p.open('x')as f:json.dump(v,f,indent=2,sort_keys=True);f.write('\n')
def load(p,n):
 spec=importlib.util.spec_from_file_location(n,p);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m
controls=[C/'name-promotion-actual-f8-root-design-review-v1.json',C/'name-promotion-actual-f8-independent-design-review-v1.json',C/'name-promotion-actual-f8-source-design-v1.json',C/'NAME_PROMOTION_ACTUAL_F8_DESIGN_V1.md',C/'name-promotion-control-f7-root-source-review-v1.json',C/'name-promotion-control-f7-linux-dependencies-v1.json',C/'name-promotion-control-f7-linux-source-pins-v1.json',C/'name-persistent-append-proof-repair-root-v1.json',C/'rocq_dependencies.py',R/'verification/check_rocq_tokens.py',Path(__file__),C/'NAME_PROMOTION_INTERNER_MEMO_F8B1_SCOPE_V1.md']
before={str(p):sha(p)for p in controls}
assert before[str(controls[0])]=='360d29624c6ca837f31958b660e0f5683292cd6be93f58a95a5399eca437271f'
assert read(controls[0])['source_implementation_authorized']is True
base=read(C/'name-promotion-control-f7-linux-dependencies-v1.json');pins=read(C/'name-promotion-control-f7-linux-source-pins-v1.json');assert pins=={n:r['sha256']for n,r in base['modules'].items()}
deps=load(C/'rocq_dependencies.py','f8b1_source_deps');tokens=load(R/'verification/check_rocq_tokens.py','f8b1_source_tokens')
rows=copy.deepcopy(base['modules']);repair=read(C/'name-persistent-append-proof-repair-root-v1.json');ops='AguaLArenaTypedNamePersistentOps';assert rows[ops]['sha256']==repair['before_sha256'];rows[ops]['sha256']=repair['after_sha256']
source=R/'rocq'/(N+'.v');assert N not in rows
rows[N]={'path':str(source.relative_to(R)),'sha256':sha(source),'imports':deps.imports(source)}
assert set(rows[N]['imports'])<=set(base['modules'])
order=base['order']+[N];targets=base['targets']+[N];seen=set();snapshots={};resolved={};generated=C/'evidence/name-promotion-control-f7-independent-source-v2/generated-source-snapshots'
for name in order:
 row=rows[name];p=Path(row['path']);p=p if p.is_absolute()else R/p
 if not p.is_relative_to(R):
  assert p.parent==Path('/workspace/.proof-native/linux-generated');local=generated/p.name
  snapshots[str(p)]={'repository_snapshot':str(local),'expected_sha256':row['sha256'],'current_live_generated_source_read':False}
 else:local=p
 assert local.is_relative_to(R)and sha(local)==row['sha256'],(name,str(local))
 assert deps.imports(local)==row['imports'],name
 assert set(row['imports'])<=seen,name
 seen.add(name);resolved[str(local)]=row['sha256']
assert len(rows)==len(order)==872 and base['module_count']==871
assert all(rows[n]==r for n,r in base['modules'].items()if n!=ops)
text=source.read_text();assert tokens.forbidden_tokens(text)==[]
clean=deps.uncomment(text);stack=[];pairs={')':'(',']':'[','}':'{'}
for ch in clean:
 if ch in '([{':stack.append(ch)
 elif ch in ')]}':assert stack and stack.pop()==pairs[ch],ch
assert stack==[]
assert len(re.findall(r'\bProof\.',clean))==len(re.findall(r'\bQed\.',clean))==3
assert not re.search(r'\b(?:Admitted|Axiom|Parameter|admit)\b',clean)
headers={}
for m in re.finditer(r'(?m)^Theorem (\w+)\b',text):
 statement=text[m.start():text.index('Proof.',m.end())].strip();headers[m.group(1)]={'text':statement,'sha256':hashlib.sha256(statement.encode()).hexdigest()}
assert len(headers)==3
newplan={**base,'modules':rows,'module_count':len(rows),'order':order,'targets':targets}
planpath=C/'name-promotion-interner-memo-f8b1-linux-dependencies-v1.json';pinpath=C/'name-promotion-interner-memo-f8b1-linux-source-pins-v1.json'
write(planpath,newplan);write(pinpath,{n:r['sha256']for n,r in rows.items()});write(E/'declaration-statements.json',headers)
write(E/'source-before.json',resolved);write(E/'controls-before.json',before);write(E/'generated-source-provenance.json',snapshots)
with(E/(N+'.v')).open('xb')as f:f.write(source.read_bytes())
after={p:sha(Path(p))for p in resolved};assert after==resolved
ca={p:sha(Path(p))for p in before};assert ca==before
write(E/'source-after.json',after);write(E/'controls-after.json',ca)
record={'schema':'name_promotion_interner_memo_f8b1_source_preparation_v1','source':{'path':str(source),'sha256':sha(source)},'plan':{'path':str(planpath),'sha256':sha(planpath)},'pins':{'path':str(pinpath),'sha256':sha(pinpath)},'scope':{'path':str(controls[-1]),'sha256':sha(controls[-1])},'source_modules':len(rows),'local_edges':sum(len(r['imports'])for r in rows.values()),'new_source_modules':[N],'new_source_lines':len(text.splitlines()),'proof_scripts':3,'public_execution_premise':'actual successful pi_n* invocation','initial_physical_memo_explicit':True,'final_frame_or_selected_endpoint_premise':False,'existing_success_records_unchanged':True,'string_frame_rederived_from_same_actual_cleared_invoke':True,'generated_sources_verified_via_retained_repository_snapshots':snapshots,'old_row_changes':{ops:{'before':repair['before_sha256'],'after':repair['after_sha256'],'root_repair_sha256':sha(C/'name-persistent-append-proof-repair-root-v1.json')}},'all_other871_rows_and_order_targets_preserved':True,'source_and_controls_before_after_equal':True,'lexical_and_balanced_delimiters_checked':True,'authoritative_coqdep_performed':False,'compiler_or_kernel_performed':False,'proof_tools_process_lock_or_native_reads':False,'existing_sources_edited':False,'old_frozen_maps_edited':False,'B2_B3_B4_or_recursive_actual_proof_claimed':False,'F9_authorized':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
prep=C/'name-promotion-interner-memo-f8b1-source-preparation-v1.json';write(prep,record)
files=[source,planpath,pinpath,prep,controls[-1],*[p for p in E.iterdir()if p.is_file()]]
manifest={'schema':'name_promotion_interner_memo_f8b1_freeze_v1','files':{str(p):sha(p)for p in files},'source_review_only':True,'proof_acceptance':False,'full_port_complete':False};write(E/'manifest.json',manifest)
for p in files+[E/'manifest.json']:p.chmod(0o444)
print(json.dumps({'source':sha(source),'plan':sha(planpath),'pins':sha(pinpath),'preparation':sha(prep),'manifest':sha(E/'manifest.json'),'modules':len(rows),'lines':len(text.splitlines()),'proofs':3}))
