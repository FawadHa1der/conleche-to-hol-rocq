#!/usr/bin/env python3
"""Source-only F6 freeze with both approved baseline repairs. No proof tools."""
from datetime import datetime, timezone
import copy
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import sys
sys.dont_write_bytecode=True
ROOT=Path(__file__).resolve().parents[3]
CLOUD=ROOT/'verification/cloud'
GENERATED=Path('/workspace/.proof-native/linux-generated')
UPSTREAM=Path('/workspace/upstream-con-agua')
DEST=CLOUD/'evidence/name-promotion-recursion-f6-source-v1'
BASEPLAN=CLOUD/'name-promotion-reader-f5-linux-dependencies-v2.json'
BASEPINS=CLOUD/'name-promotion-reader-f5-linux-source-pins-v2.json'
PLAN=CLOUD/'name-promotion-recursion-f6-linux-dependencies-v1.json'
PINS=CLOUD/'name-promotion-recursion-f6-linux-source-pins-v1.json'
PREP=CLOUD/'name-promotion-recursion-f6-source-preparation-v1.json'
SCOPE=CLOUD/'NAME_PROMOTION_RECURSION_F6_SOURCE_SCOPE_V1.md'
AUDITOR=CLOUD/'evidence/audit-name-promotion-recursion-f6-source-v1.py'
NAMES=['AguaLArenaTypedNamePromotionMeaning','AguaLArenaTypedNamePromotionExtension',
       'AguaLArenaTypedNamePromotionChecked','AguaLArenaTypedNamePromotionSuccess']
REPAIRS={
 'AguaLArenaNameLiveSliceFrame':('bccf4d56c8ac60dd1d999ee49ec982baf29b27998cc66a7008d47a109c21dc94',
  '3e78d1fa9113b13d221a9d20afe18c8d2170bdaf3ed6fbe0bbbb7799e35b4d1d'),
 'AguaLArenaTypedNamePersistentOps':('d888115241b22c1cfad175bf0dd973c9343d11eab162e0fd7ad5042b5f1a289a',
  '805e7aaf0b864bbbebafe7e19dac2c90dfbd36c84af9e524b2be1891e8f785a9')}
ANCHORS={
 'name-promotion-reader-f5-root-source-review-v1.json':'2d81efb6456493f9ed67c33df69f7e011d43e868ce21944e63307082295aa6ac',
 'name-promotion-reader-f5-linux-dependencies-v1.json':'c6968e184ff1e7680adf58561aa450af67ed8f9b37a64f6b4a23e3cba6e977f9',
 'name-promotion-reader-f5-linux-source-pins-v1.json':'c393c54bce0a9ead83922302d17ca0f59f0dfc1294a8c31653401d6bf199ce24',
 'name-promotion-memo-f4-linux-dependencies-v1.json':'8afbaf4a54929c7f9b24d43b98fbbdc2a5b481586347f7ce417c7d43cbbac7d5',
 'persistent-string-promotion-linux-dependencies-v1.json':'14148af783dbc1a0e3ba20bba62814054593725bce09fa2fd44030deb24d2fcb',
 'name-live-slice-kind-repair-v1.json':'a152d5a84f1429957fcc810f7c92c38e9ab8ed41a13e14d254410147d0fdeaf1',
 'name-persistent-fresh-argument-repair-v1.json':'a91ce5ef59683e3a25e403cc2a156fe076b9a6fa0ebd1b64b31bc48e65352e96',
 'persistent-string-promotion-launch-candidate-v3.json':'b1648a6a4f33918d39322c8709b8c41fcaae8f850d129d17dfbe3dc7a432b2a5',
 'persistent-string-promotion-linux-dependencies-v3.json':'59522be00153df15d95b64e963204d6b07a81a0964b001a9409170c3a5e5b4a3',
 'persistent-string-promotion-linux-source-pins-v3.json':'11e43b746d4af9cf164100830aee154dbb9f4c6c69ddd9099302d61611bec9fe',
 'evidence/persistent-string-promotion-launch-source-v3/manifest.json':'cf493409d23de8a6ad8220041be1bb1f06029386451671a0449a302115970e08',
 'rocq_dependencies.py':'e2edb01b96f53cdc9a9111367ea007a1b89ba282a8e94b59baebb14d6ee4145c'}


def sha(path):return hashlib.sha256(Path(path).read_bytes()).hexdigest()
def read(path):return json.loads(Path(path).read_bytes())
def ref(path):return {'path':str(path),'sha256':sha(path)}
def write_bytes(path,data):
 with Path(path).open('xb')as out:out.write(data);out.flush();os.fsync(out.fileno())
def write(path,value):write_bytes(path,(json.dumps(value,indent=2,sort_keys=True)+'\n').encode())
def allowed(path):
 p=Path(path)
 return (p.is_relative_to(ROOT)or p.is_relative_to(UPSTREAM)or(p.is_relative_to(GENERATED)and p.suffix=='.v'))and p.suffix not in('.vo','.vos','.vok','.glob','.tar','.gz','.zip')


def main():
 for p in(DEST,BASEPLAN,BASEPINS,PLAN,PINS,PREP):assert not p.exists()and not p.is_symlink(),p
 controls={str(CLOUD/n):h for n,h in ANCHORS.items()}
 for p,h in controls.items():assert sha(p)==h,p
 root=read(CLOUD/'name-promotion-reader-f5-root-source-review-v1.json')
 assert root['checked_inputs']==len(root['checked_files'])==1063
 for p,h in root['checked_files'].items():
  assert allowed(p),p
  assert p not in controls or controls[p]==h,p
  controls[p]=h
 for p in(Path(__file__),SCOPE,AUDITOR,ROOT/'verification/check_rocq_tokens.py',
          UPSTREAM/'vendor/con-ron/ConRon/Arena/Promote.lean'):
  assert allowed(p);controls[str(p)]=sha(p)
 for p,h in controls.items():assert sha(p)==h,p
 historical=root['historical_source_resolution'][0]
 old_snapshots={
  'AguaLArenaNameLiveSliceFrame':CLOUD/'evidence/name-promotion-memo-f4-independent-source-v1/AguaLArenaNameLiveSliceFrame.review-baseline.v',
  'AguaLArenaTypedNamePersistentOps':Path(historical['snapshot_path'])}
 replacements={
  'AguaLArenaNameLiveSliceFrame':(
   'Theorem grow0_name_memory st m final fuel h : NStoreNumbersFit st ->',
   'Theorem grow0_name_memory st m final fuel (h:handle NameKind) : NStoreNumbersFit st ->'),
  'AguaLArenaTypedNamePersistentOps':(
   ' apply n_at_new_absent;apply n_fresh_at_new;[exact n_persistent_tier|exact Cap].',
   ' exact(n_at_new_absent(nPers st)v(nPersistentFresh st v)\n  (n_fresh_at_new(nPers st)v(HW 0)n_persistent_tier Cap)).')}
 deltas={}
 for n,(before_hash,after_hash)in REPAIRS.items():
  oldpath=old_snapshots[n];current=ROOT/'rocq'/(n+'.v');old=oldpath.read_text();new=current.read_text();a,b=replacements[n]
  assert sha(oldpath)==before_hash and sha(current)==after_hash
  assert old.count(a)==1 and old.replace(a,b)==new,n
  deltas[n]={'historical':ref(oldpath),'current':ref(current),'single_exact_replacement':{'before':a,'after':b},
   'historical_snapshot_unchanged':True,'repaired_compiler_or_kernel_acceptance_claimed':False}
 sys.path.insert(0,str(CLOUD));import rocq_dependencies as deps
 sys.path.insert(0,str(ROOT/'verification'));import check_rocq_tokens as scanner
 old=read(CLOUD/'name-promotion-reader-f5-linux-dependencies-v1.json')
 assert read(CLOUD/'name-promotion-reader-f5-linux-source-pins-v1.json')=={n:r['sha256']for n,r in old['modules'].items()}
 base=deps.plan(old['targets'],extra_roots=[GENERATED]);expected=copy.deepcopy(old)
 assert expected['modules']['AguaLArenaNameLiveSliceFrame']['sha256']==REPAIRS['AguaLArenaNameLiveSliceFrame'][1]
 assert expected['modules']['AguaLArenaTypedNamePersistentOps']['sha256']==REPAIRS['AguaLArenaTypedNamePersistentOps'][0]
 expected['modules']['AguaLArenaTypedNamePersistentOps']['sha256']=REPAIRS['AguaLArenaTypedNamePersistentOps'][1]
 assert base==expected and base['module_count']==861
 old855=read(CLOUD/'name-promotion-memo-f4-linux-dependencies-v1.json')
 old694=read(CLOUD/'persistent-string-promotion-linux-dependencies-v1.json')
 for historicalplan in(old855,old694):
  assert base['order'][:historicalplan['module_count']]==historicalplan['order']
  for n,r in historicalplan['modules'].items():
   expectedrow=copy.deepcopy(r)
   if n in REPAIRS:
    assert r['sha256']==REPAIRS[n][0];expectedrow['sha256']=REPAIRS[n][1]
   assert base['modules'][n]==expectedrow,n
 plan=deps.plan(base['targets']+NAMES,extra_roots=[GENERATED])
 assert plan['module_count']==len(plan['order'])==len(plan['modules'])==865
 assert plan['order'][:861]==base['order']and plan['targets']==base['targets']+NAMES
 assert all(plan['modules'][n]==r for n,r in base['modules'].items())
 assert [n for n in plan['order']if n not in base['modules']]==NAMES
 edges=sum(len(r['imports'])for r in plan['modules'].values());assert edges==8505
 before={};seen=set()
 for n in plan['order']:
  r=plan['modules'][n];p=(ROOT/r['path']).resolve(strict=True)
  assert allowed(p)and p.suffix=='.v'and sha(p)==r['sha256']and deps.imports(p)==r['imports'],n
  assert set(r['imports'])<=seen,n
  seen.add(n);before[str(p)]=r['sha256']
 sources={}
 for name,count in zip(NAMES,[6,5,8,3]):
  path=ROOT/'rocq'/(name+'.v');text=path.read_text();lexical=deps.uncomment(text)
  assert not scanner.forbidden_tokens(text)
  assert lexical.count('Proof.')==lexical.count('Qed.')==count
  stack=[]
  for token in lexical:
   if token in '([{':stack.append(token)
   elif token in ')]}':assert stack.pop()=='([{'[')]}'.index(token)]
  assert not stack
  statements=re.findall(r'(?m)^((?:Theorem|Lemma)\s+(\w+)\b.*?)(?=\nProof\.)',text,re.S)
  audits=re.findall(r'(?m)^Print Assumptions ([\w.]+)\.$',text)
  assert len(statements)==count and set(audits)=={name+'.'+n for _,n in statements}
  sources[name]={'path':str(path),'sha256':sha(path),'line_count':len(text.splitlines()),'proof_qed_pairs':count,
   'direct_imports':deps.imports(path),'print_assumptions_targets':audits,
   'statements':{n:{'text':s,'sha256':hashlib.sha256(s.encode()).hexdigest()}for s,n in statements}}
 assert sum(r['line_count']for r in sources.values())==482
 spec=importlib.util.spec_from_file_location('f6_source_audit',AUDITOR);module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
 audit=module.audit();assert len(audit['branch_correspondence'])==7 and audit['exact_child_calls']==2
 DEST.mkdir(exist_ok=False);(DEST/'sources').mkdir()
 for name in NAMES:write_bytes(DEST/'sources'/(name+'.v'),(ROOT/'rocq'/(name+'.v')).read_bytes())
 write(BASEPLAN,base);write(BASEPINS,{n:r['sha256']for n,r in base['modules'].items()})
 write(PLAN,plan);write(PINS,{n:r['sha256']for n,r in plan['modules'].items()})
 write(DEST/'closure-source-before.json',before);write(DEST/'bound-controls-before.json',controls)
 write(DEST/'declaration-statements.json',sources);write(DEST/'anchored-source-audit.json',audit)
 write(DEST/'source-deltas.json',{'schema':'name_promotion_recursion_f6_historical_current_deltas_v1',
  'repairs':deltas,'historical861_plan':ref(CLOUD/'name-promotion-reader-f5-linux-dependencies-v1.json'),
  'successor861_plan':ref(BASEPLAN),'successor861_pins':ref(BASEPINS),
  'only_one_hash_changes_from861':True,'only_two_approved_hashes_change_from_original855_and694':True,
  'all_row_imports_order_targets_and_other_hashes_unchanged':True,'old_controls_preserved':True,
  'no_launch_request':True,'proof_acceptance':False,'full_port_complete':False})
 after={p:sha(p)for p in before};controlafter={p:sha(p)for p in controls}
 assert before==after and controls==controlafter
 write(DEST/'closure-source-after.json',after);write(DEST/'bound-controls-after.json',controlafter)
 preparation={'schema':'name_promotion_recursion_f6_source_preparation_v1',
  'status':'four_new_source_companions_pending_independent_review_and_actual_proof_checks',
  'recorded_utc':datetime.now(timezone.utc).isoformat(),'root_authorization':ref(CLOUD/'name-promotion-reader-f5-root-source-review-v1.json'),
  'scope':ref(SCOPE),'preparation_script':ref(Path(__file__)),'sources':sources,
  'new_modules':4,'new_source_lines':482,'new_proof_scripts':22,'source_modules':865,'local_import_edges':edges,
  'successor861_plan':ref(BASEPLAN),'successor861_pins':ref(BASEPINS),'plan':ref(PLAN),'source_pins':ref(PINS),
  'historical_current_deltas':ref(DEST/'source-deltas.json'),'anchored_source_audit':ref(DEST/'anchored-source-audit.json'),
  'source_audit_script':ref(AUDITOR),'source_statements_frozen':ref(DEST/'declaration-statements.json'),
  'added_existing_prerequisites':[],'added_new_modules_in_order':NAMES,'inherited_root_review_input_count':1063,
  'bound_control_count':len(controls),'all_source_and_bound_control_before_after_equal':True,
  'entire_corrected861_rows_order_targets_preserved_before_additions':True,'all_old_frozen_controls_preserved':True,
  'computation':'Fuel0 before persistence; scratch memo hit before view; parent recursion at predecessor fuel; anonymous no child call; checked persistent interning then original-key overriding insertion into returned memo.',
  'public_preconditions':['Original eleven-clause NPromotionWFAt','NStoreNumbersFit','NStoreStringsValid','Explicit initial NamePromotionMemoSound','Live input','Concrete nPromoteChecked result'],
  'derived_postconditions':['Existential threaded rank','All eleven WF clauses','Numeric and string overlays','Old live views, derived, scratch, mode, ranks, finite-fuel and canonical meanings','Live persistent result','Original canonical meaning and common Some-name','Sound returned memo after overriding insert'],
  'empty_specialization':'Empty logical memo only, not physical epoch clear.',
  'excluded_claims':['No totality or capacity-success theorem','No exact source error identity','No actual Fn1347/Fn1307 execution','No recursive endpoint/frame callback','No same-parent or immediate-view equality','No clear/reset/physical memory or synchronized AM/four-store theorem','No F7-F9 implementation'],
  'actual_coqdep_comparison_performed':False,'existing_v_sources_edited_by_this_task':False,
  'live_runtime_build_prefix_object_or_actual_job_artifacts_read':False,
  'compiler_coqdep_kernel_hol_or_native_executed':False,'proof_lock_acquired':False,'actual_job_started':False,
  'execution_authorization':False,'ready':False,'proof_acceptance':False,'full_port_complete':False}
 write(PREP,preparation)
 files=[Path(__file__),AUDITOR,SCOPE,BASEPLAN,BASEPINS,PLAN,PINS,PREP,*sorted(p for p in DEST.rglob('*')if p.is_file())]
 write(DEST/'manifest.json',{'schema':'name_promotion_recursion_f6_source_freeze_v1',
  'files':{str(p.relative_to(ROOT)):sha(p)for p in files},'source_modules':865,'new_proof_scripts':22,
  'proof_tools_executed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
 for p in[*files,DEST/'manifest.json']:p.chmod(0o444)
 print(json.dumps({'preparation':ref(PREP),'manifest':ref(DEST/'manifest.json'),'plan':ref(PLAN),'pins':ref(PINS),
  'successor861_plan':ref(BASEPLAN),'successor861_pins':ref(BASEPINS),'sources':{n:r['sha256']for n,r in sources.items()},
  'source_modules':865,'local_import_edges':edges,'new_source_lines':482,'new_proof_scripts':22,
  'proof_tools_executed':False,'full_port_complete':False},indent=2))

if __name__=='__main__':main()
