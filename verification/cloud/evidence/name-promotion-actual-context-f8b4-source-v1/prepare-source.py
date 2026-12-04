"""Repository-only B4 source preparation; no proof/native process or locks."""
import copy,hashlib,importlib.util,json,os,re,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence/name-promotion-actual-context-f8b4-source-v1'
NAMES=['AguaLArenaNamePromotionActualContext']
def guard(event,args):
 if event in ('subprocess.Popen','os.system','os.fork','fcntl.flock'):raise RuntimeError('actual process/lock forbidden')
 if event=='open'and isinstance(args[0],(str,bytes))and os.fsdecode(args[0]).startswith(('/workspace/.proof-native','/workspace/.proof-linux','/proc/')):raise RuntimeError('actual native/proc read forbidden')
sys.addaudithook(guard)
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def read(p):return json.loads(p.read_text())
def write(p,v):
 with p.open('x')as f:json.dump(v,f,indent=2,sort_keys=True);f.write('\n')
def load(p,name):
 spec=importlib.util.spec_from_file_location(name,p);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m
controls=[C/'name-promotion-actual-f8-root-design-review-v1.json',C/'name-promotion-actual-f8-independent-design-review-v1.json',C/'name-promotion-arm-reads-f8b23-source-preparation-v1.json',C/'evidence/name-promotion-arm-reads-f8b23-source-v1/manifest.json',C/'name-promotion-arm-reads-f8b23-linux-dependencies-v1.json',C/'name-promotion-arm-reads-f8b23-linux-source-pins-v1.json',C/'name-promotion-interner-memo-f8b1-root-source-review-v1.json',C/'name-promotion-interner-memo-f8b1-independent-source-review-v1.json',C/'name-persistent-append-proof-repair-root-v1.json',C/'rocq_dependencies.py',R/'verification/check_rocq_tokens.py',Path(__file__),C/'NAME_PROMOTION_ACTUAL_CONTEXT_F8B4_SCOPE_V1.md']
before={str(p):sha(p)for p in controls};assert before[str(controls[0])]=='360d29624c6ca837f31958b660e0f5683292cd6be93f58a95a5399eca437271f'
assert before[str(controls[4])]=='84b9a84729c4c1188d0f8112d4ce250457cf20bff39ccf705b364023fbb0562f'
assert before[str(controls[5])]=='dfa4a83872636a1bf3b7580cc080267a98fa59bd2f6abd3ef65d791b1739c6ad'
assert before[str(controls[6])]=='be7625969d01a8e4edf93554787e86c700c42ab032d8676ffeb1f9d2efe24ece'
base=read(controls[4]);pins=read(controls[5]);assert base['module_count']==874 and pins=={n:r['sha256']for n,r in base['modules'].items()}
deps=load(C/'rocq_dependencies.py','f8b4_deps');scanner=load(R/'verification/check_rocq_tokens.py','f8b4_tokens')
rows=copy.deepcopy(base['modules']);sources={}
for name in NAMES:
 p=R/'rocq'/(name+'.v');assert name not in rows;text=p.read_text();imports=deps.imports(p);assert set(imports)<=set(base['modules'])
 rows[name]={'path':str(p.relative_to(R)),'sha256':sha(p),'imports':imports};clean=deps.uncomment(text)
 assert scanner.forbidden_tokens(text)==[] and not re.search(r'\b(?:Admitted|Axiom|Parameter|admit)\b',clean)
 stack=[];pair={')':'(',']':'[','}':'{'}
 for ch in clean:
  if ch in '([{':stack.append(ch)
  elif ch in ')]}':assert stack and stack.pop()==pair[ch]
 assert not stack
 proofs=len(re.findall(r'\bProof\.',clean));assert proofs==len(re.findall(r'\bQed\.',clean))==3
 assert len(re.findall(r'^ pn_context_\w+:',clean,re.M))==8
 assert len(re.findall(r'^ pn_code_\w+:',clean,re.M))==23
 assert len(re.findall(r'^ pn_interner_\w+:',clean,re.M))==9
 declarations={}
 for m in re.finditer(r'(?m)^(?:Theorem|Lemma|Definition|Record) (\w+)\b',text):
  end=text.find('Proof.',m.end());nxt=re.search(r'(?m)^(?:Theorem|Lemma|Definition|Record|End) ',text[m.end():]);limit=m.end()+nxt.start()if nxt else len(text);part=text[m.start():min(end if end!=-1 else len(text),limit)].strip();declarations[m.group(1)]={'text':part,'sha256':hashlib.sha256(part.encode()).hexdigest()}
 sources[name]={'path':str(p),'sha256':sha(p),'lines':len(text.splitlines()),'proofs':proofs,'imports':imports,'declarations':declarations}
order=base['order']+NAMES;seen=set();resolved={};external={};gen=C/'evidence/name-promotion-control-f7-independent-source-v2/generated-source-snapshots'
for name in order:
 row=rows[name];p=Path(row['path']);p=p if p.is_absolute()else R/p
 if not p.is_relative_to(R):
  assert p.parent==Path('/workspace/.proof-native/linux-generated');local=gen/p.name;external[str(p)]={'retained_snapshot':str(local),'expected_sha256':row['sha256'],'live_source_read':False}
 else:local=p
 assert local.is_relative_to(R)and sha(local)==row['sha256'],name
 assert deps.imports(local)==row['imports']and set(row['imports'])<=seen,name
 seen.add(name);resolved[str(local)]=row['sha256']
assert len(rows)==len(order)==875 and all(rows[n]==r for n,r in base['modules'].items())
plan={**base,'module_count':len(rows),'modules':rows,'order':order,'targets':base['targets']+NAMES}
planpath=C/'name-promotion-actual-context-f8b4-linux-dependencies-v1.json';pinpath=C/'name-promotion-actual-context-f8b4-linux-source-pins-v1.json';write(planpath,plan);write(pinpath,{n:r['sha256']for n,r in rows.items()})
for name in NAMES:
 with(E/(name+'.v')).open('xb')as f:f.write((R/'rocq'/(name+'.v')).read_bytes())
write(E/'declaration-statements.json',sources);write(E/'source-before.json',resolved);write(E/'controls-before.json',before)
after={p:sha(Path(p))for p in resolved};assert after==resolved;ca={p:sha(Path(p))for p in before};assert ca==before;write(E/'source-after.json',after);write(E/'controls-after.json',ca)
record={'schema':'name_promotion_actual_context_f8b4_source_preparation_v1','sources':sources,'plan':{'path':str(planpath),'sha256':sha(planpath)},'pins':{'path':str(pinpath),'sha256':sha(pinpath)},'source_modules':len(rows),'local_edges':sum(len(r['imports'])for r in rows.values()),'new_source_lines':sum(r['lines']for r in sources.values()),'new_proof_scripts':sum(r['proofs']for r in sources.values()),'all874_previous_rows_and_order_targets_preserved':True,'current_PersistentOps_sha256':rows['AguaLArenaTypedNamePersistentOps']['sha256'],'generated_source_resolution':external,'all_source_and_controls_before_after_equal':True,'source_lexical_import_topology_checks_only':True,'initial_context_exact_eight_fields':True,'helper_code_exact21lookups_plus2WordBases':True,'successor_physical_context_from_frozen_B1':True,'successor_overlays_extension_and_memo_soundness_derived':True,'raw_flag_and_pool_keep_retained':True,'final_context_or_callback_public_premises':False,'recursive_actual_F8_theorem_claimed':False,'B4_source_candidate_only':True,'F9_claimed':False,'actual_coqdep_compiler_kernel_native_process_or_lock':False,'existing_source_or_frozen_map_edits':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
prep=C/'name-promotion-actual-context-f8b4-source-preparation-v1.json';write(prep,record)
files=[planpath,pinpath,prep,controls[-1],*[R/'rocq'/(n+'.v')for n in NAMES],*[p for p in E.iterdir()if p.is_file()]];write(E/'manifest.json',{'schema':'name_promotion_actual_context_f8b4_source_freeze_v1','files':{str(p):sha(p)for p in files},'source_only':True,'proof_acceptance':False,'full_port_complete':False})
for p in files+[E/'manifest.json']:p.chmod(0o444)
print(json.dumps({'sources':{n:sources[n]['sha256']for n in NAMES},'plan':sha(planpath),'pins':sha(pinpath),'preparation':sha(prep),'manifest':sha(E/'manifest.json'),'modules':len(rows),'lines':record['new_source_lines'],'proofs':record['new_proof_scripts']}))
