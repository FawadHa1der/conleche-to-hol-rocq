#!/usr/bin/env python3
"""Pure F5 source freeze and explicitly repaired855 successor. No proof tools."""
from datetime import datetime, timezone
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import sys
sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[3]
CLOUD = ROOT / 'verification/cloud'
GENERATED = Path('/workspace/.proof-native/linux-generated')
UPSTREAM = Path('/workspace/upstream-con-agua')
DEST = CLOUD / 'evidence/name-promotion-reader-f5-source-v1'
BASEPLAN = CLOUD / 'name-promotion-memo-f4-linux-dependencies-v2.json'
BASEPINS = CLOUD / 'name-promotion-memo-f4-linux-source-pins-v2.json'
PLAN = CLOUD / 'name-promotion-reader-f5-linux-dependencies-v1.json'
PINS = CLOUD / 'name-promotion-reader-f5-linux-source-pins-v1.json'
PREP = CLOUD / 'name-promotion-reader-f5-source-preparation-v1.json'
SCOPE = CLOUD / 'NAME_PROMOTION_READER_F5_SOURCE_SCOPE_V1.md'
AUDITOR = CLOUD / 'evidence/audit-name-promotion-reader-f5-literals-v1.py'
NAMES = ['AguaLArenaNamePromotionReadback', 'AguaLArenaTypedNamePromotionReaders', 'AguaLArenaNamePromotionReaderExpr']
REPAIRED = 'AguaLArenaNameLiveSliceFrame'
BEFORE = 'bccf4d56c8ac60dd1d999ee49ec982baf29b27998cc66a7008d47a109c21dc94'
AFTER = '3e78d1fa9113b13d221a9d20afe18c8d2170bdaf3ed6fbe0bbbb7799e35b4d1d'
ANCHORS = {
 'name-promotion-memo-f4-root-source-review-v1.json': '87e61b984f48b3110316701924fa82cd2a91b06c114991dba6aa39047b68d6ac',
 'name-promotion-memo-f4-linux-dependencies-v1.json': '8afbaf4a54929c7f9b24d43b98fbbdc2a5b481586347f7ce417c7d43cbbac7d5',
 'name-promotion-memo-f4-linux-source-pins-v1.json': 'a33d56e0cd8809794767d550cbab8674e8c24c55f98cd77569248690fa1c91f3',
 'name-live-slice-kind-repair-v1.json': 'a152d5a84f1429957fcc810f7c92c38e9ab8ed41a13e14d254410147d0fdeaf1',
 'persistent-string-promotion-linux-dependencies-v2.json': 'ebba1539a7b58caa946c8986f3dab6a2d17ee40119ae2a640ccbd8374dcc65e4',
 'persistent-string-promotion-linux-source-pins-v2.json': 'a425c3e8e87d892d3137bf7f357d3694c22f7b4fca2378f7a69778adde7c67fc',
 'persistent-string-promotion-launch-candidate-v2.json': '668b73a46e6c29d4236b3321c9f4f0cc3cd21349e0bed5f4680c2af24196f727',
 'evidence/persistent-string-promotion-launch-source-v2/manifest.json': 'd8f380748f0549a08fc3902bb49b9ac5fefa85c9ac123f0b4b3e6ad5d5953e76',
 'rocq_dependencies.py': 'e2edb01b96f53cdc9a9111367ea007a1b89ba282a8e94b59baebb14d6ee4145c',
}


def sha(path):
 return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def read(path):
 return json.loads(Path(path).read_bytes())

def ref(path):
 return {'path': str(path), 'sha256': sha(path)}

def write_bytes(path, data):
 with Path(path).open('xb') as stream:
  stream.write(data); stream.flush(); os.fsync(stream.fileno())

def write(path, value):
 write_bytes(path, (json.dumps(value, indent=2, sort_keys=True)+'\n').encode())

def allowed(path):
 path = Path(path)
 return (path.is_relative_to(ROOT) or path.is_relative_to(UPSTREAM) or
         (path.is_relative_to(GENERATED) and path.suffix == '.v')) and path.suffix not in ('.vo', '.vos', '.vok', '.glob', '.tar', '.gz', '.zip')


def main():
 for path in (DEST, BASEPLAN, BASEPINS, PLAN, PINS, PREP):
  assert not path.exists() and not path.is_symlink(), path
 controls = {str(CLOUD/name): digest for name,digest in ANCHORS.items()}
 for path,digest in controls.items(): assert sha(path)==digest, path
 root = read(CLOUD/'name-promotion-memo-f4-root-source-review-v1.json')
 assert root['checked_inputs']==len(root['checked_files'])==1017
 for path,digest in root['checked_files'].items():
  assert allowed(path), path
  assert path not in controls or controls[path]==digest, path
  controls[path]=digest
 for path in (Path(__file__), SCOPE, AUDITOR, ROOT/'verification/check_rocq_tokens.py', GENERATED/'AguaCheckerSourcePart040.v', GENERATED/'AguaCheckerSourceData.v'):
  assert allowed(path); controls[str(path)]=sha(path)
 for path,digest in controls.items(): assert sha(path)==digest, path
 historical = root['historical_source_resolution'][0]
 assert historical['original_path']==str(ROOT/'rocq'/(REPAIRED+'.v'))
 assert historical['historical_sha256']==BEFORE and historical['current_sha256']==AFTER
 oldtext=Path(historical['preserved_snapshot']).read_text()
 current=Path(historical['original_path']).read_text()
 oldbinder='Theorem grow0_name_memory st m final fuel h : NStoreNumbersFit st ->'
 newbinder='Theorem grow0_name_memory st m final fuel (h:handle NameKind) : NStoreNumbersFit st ->'
 assert oldtext.count(oldbinder)==1 and oldtext.replace(oldbinder,newbinder)==current
 assert sha(historical['preserved_snapshot'])==BEFORE and sha(historical['original_path'])==AFTER
 sys.path.insert(0,str(CLOUD)); import rocq_dependencies as deps
 sys.path.insert(0,str(ROOT/'verification')); import check_rocq_tokens as scanner
 old=read(CLOUD/'name-promotion-memo-f4-linux-dependencies-v1.json')
 assert read(CLOUD/'name-promotion-memo-f4-linux-source-pins-v1.json')=={n:r['sha256']for n,r in old['modules'].items()}
 base=deps.plan(old['targets'],extra_roots=[GENERATED])
 expected=json.loads(json.dumps(old)); expected['modules'][REPAIRED]['sha256']=AFTER
 assert old['modules'][REPAIRED]['sha256']==BEFORE and base==expected
 assert base['module_count']==855 and sum(len(r['imports'])for r in base['modules'].values())==8369
 plan=deps.plan(base['targets']+NAMES,extra_roots=[GENERATED])
 assert plan['module_count']==len(plan['order'])==len(plan['modules'])==861
 assert plan['order'][:855]==base['order'] and plan['targets']==base['targets']+NAMES
 assert all(plan['modules'][n]==r for n,r in base['modules'].items())
 added=[n for n in plan['order'] if n not in base['modules']]
 existing=[n for n in added if n not in NAMES]
 assert existing==['AguaLArenaHandleWideRead','AguaLArenaHandleDecodedRead','AguaLArenaNameRecProjection']
 assert [n for n in added if n in NAMES]==NAMES
 edges=sum(len(r['imports'])for r in plan['modules'].values()); assert edges==8464
 before={}; seen=set()
 for n in plan['order']:
  r=plan['modules'][n]; p=(ROOT/r['path']).resolve(strict=True)
  assert allowed(p) and p.suffix=='.v' and sha(p)==r['sha256'] and deps.imports(p)==r['imports'], n
  assert set(r['imports'])<=seen, n
  seen.add(n); before[str(p)]=r['sha256']
 sources={}
 for name,count in zip(NAMES,[3,7,12]):
  path=ROOT/'rocq'/(name+'.v'); text=path.read_text(); lexical=deps.uncomment(text)
  assert not scanner.forbidden_tokens(text)
  assert lexical.count('Proof.')==lexical.count('Qed.')==count
  stack=[]
  for token in lexical:
   if token in '([{': stack.append(token)
   elif token in ')]}': assert stack.pop()=='([{'[')]}'.index(token)]
  assert not stack
  statements=re.findall(r'(?m)^((?:Theorem|Lemma)\s+(\w+)\b.*?)(?=\nProof\.)',text,re.S)
  audits=re.findall(r'(?m)^Print Assumptions ([\w.]+)\.$',text)
  assert len(statements)==count and set(audits)=={name+'.'+n for _,n in statements}
  sources[name]={'path':str(path),'sha256':sha(path),'line_count':len(text.splitlines()),'proof_qed_pairs':count,
   'direct_imports':deps.imports(path),'print_assumptions_targets':audits,
   'statements':{n:{'text':s,'sha256':hashlib.sha256(s.encode()).hexdigest()}for s,n in statements}}
 assert sum(r['line_count']for r in sources.values())==376
 spec=importlib.util.spec_from_file_location('f5_source_audit',AUDITOR); auditmodule=importlib.util.module_from_spec(spec); spec.loader.exec_module(auditmodule)
 audit=auditmodule.audit(); assert audit['exact_subtree_checks']==16
 DEST.mkdir(exist_ok=False); (DEST/'sources').mkdir()
 for name in NAMES: write_bytes(DEST/'sources'/(name+'.v'),(ROOT/'rocq'/(name+'.v')).read_bytes())
 write(BASEPLAN,base); write(BASEPINS,{n:r['sha256']for n,r in base['modules'].items()})
 write(PLAN,plan); write(PINS,{n:r['sha256']for n,r in plan['modules'].items()})
 write(DEST/'closure-source-before.json',before); write(DEST/'bound-controls-before.json',controls)
 write(DEST/'declaration-statements.json',sources); write(DEST/'literal-source-audit.json',audit)
 delta={'schema':'name_promotion_reader_f5_historical_current_delta_v1','historical855_plan':ref(CLOUD/'name-promotion-memo-f4-linux-dependencies-v1.json'),
  'successor855_plan':ref(BASEPLAN),'successor855_pins':ref(BASEPINS),'original_module':REPAIRED,
  'historical':ref(historical['preserved_snapshot']),'current':ref(historical['original_path']),
  'only_source_text_replacement':{'before':oldbinder,'after':newbinder},
  'historical855_target_order_imports_all_row_fields_except_one_hash_preserved':True,
  'old_statement_elaboration_claimed':False,'root_repair':ref(CLOUD/'name-live-slice-kind-repair-v1.json'),
  'all_old_control_bytes_preserved':True,'no_new_launch_request':True,'proof_acceptance':False,'full_port_complete':False}
 write(DEST/'source-delta.json',delta)
 after={p:sha(p)for p in before}; controlafter={p:sha(p)for p in controls}
 assert before==after and controls==controlafter
 write(DEST/'closure-source-after.json',after); write(DEST/'bound-controls-after.json',controlafter)
 preparation={'schema':'name_promotion_reader_f5_source_preparation_v1','status':'three_new_source_companions_pending_independent_review_and_actual_proof_checks',
  'recorded_utc':datetime.now(timezone.utc).isoformat(),'root_authorization':ref(CLOUD/'name-promotion-memo-f4-root-source-review-v1.json'),
  'scope':ref(SCOPE),'preparation_script':ref(Path(__file__)),'sources':sources,
  'new_modules':3,'new_source_lines':376,'new_proof_scripts':22,'source_modules':861,'local_import_edges':edges,
  'successor855_plan':ref(BASEPLAN),'successor855_pins':ref(BASEPINS),'plan':ref(PLAN),'source_pins':ref(PINS),
  'historical_current_delta':ref(DEST/'source-delta.json'),'literal_source_audit':ref(DEST/'literal-source-audit.json'),
  'literal_audit_script':ref(AUDITOR),'source_statements_frozen':ref(DEST/'declaration-statements.json'),
  'added_existing_prerequisites':existing,'added_new_modules_in_order':NAMES,'inherited_root_review_input_count':1017,
  'bound_control_count':len(controls),'all_source_and_bound_control_before_after_equal':True,
  'whole_successor855_rows_order_targets_preserved_before_additions':True,'old855_and_all_old_controls_preserved':True,
  'semantic_scope':'Initial live view yields exact physical fields and guards; explicit UTF8/slice and numeric-fit overlays; original eleven-clause child liveness/rank; successful checked expressions yield their observations.',
  'saved_query_transport':'Separate pure PoolSlKeep lemma; future actual recursive execution must derive Keep and the promoted parent.',
  'fuel_clear_recursion_boundary':'No statement/call decomposition, totality, source/interpreter-fuel relation, recursive result, memo probe/clear or scratch reset; F6-F9 unauthorized.',
  'actual_coqdep_comparison_performed':False,'existing_v_sources_edited_by_this_task':False,
  'live_build_prefix_object_or_actual_job_artifacts_read':False,'compiler_coqdep_kernel_hol_or_native_executed':False,
  'proof_lock_acquired':False,'actual_job_started':False,'execution_authorization':False,'ready':False,'proof_acceptance':False,'full_port_complete':False}
 write(PREP,preparation)
 files=[Path(__file__),AUDITOR,SCOPE,BASEPLAN,BASEPINS,PLAN,PINS,PREP,*sorted(p for p in DEST.rglob('*')if p.is_file())]
 write(DEST/'manifest.json',{'schema':'name_promotion_reader_f5_source_freeze_v1','files':{str(p.relative_to(ROOT)):sha(p)for p in files},
  'source_modules':861,'new_proof_scripts':22,'proof_tools_executed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
 for p in [*files,DEST/'manifest.json']: p.chmod(0o444)
 print(json.dumps({'preparation':ref(PREP),'manifest':ref(DEST/'manifest.json'),'plan':ref(PLAN),'pins':ref(PINS),
  'successor855_plan':ref(BASEPLAN),'successor855_pins':ref(BASEPINS),'sources':{n:r['sha256']for n,r in sources.items()},
  'source_modules':861,'local_import_edges':edges,'new_source_lines':376,'new_proof_scripts':22,
  'proof_tools_executed':False,'full_port_complete':False},indent=2))

if __name__=='__main__': main()
