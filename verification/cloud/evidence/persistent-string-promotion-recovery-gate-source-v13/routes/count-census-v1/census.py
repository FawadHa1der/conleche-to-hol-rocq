"""Declared closure and lstat census only. Never opens a native input payload."""
import ast,hashlib,json,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-recovery-gate-source-v13/routes/count-census-v1'
checked={};components=[];raw={};consumed={};raw_conflicts=[];conflicts=[];translations=[];identities={}
def read(path,sha=None):
 p=Path(path);s=p.lstat();assert p.is_relative_to(C)and stat.S_ISREG(s.st_mode)and s.st_size<=16*2**20 and p.suffix in('.json','.py')
 b=p.read_bytes();h=hashlib.sha256(b).hexdigest();assert sha is None or h==sha;checked[str(p)]=h;return b
def doc(ref):return json.loads(read(ref['path'],ref['sha256']))
def ref(path):return {'path':str(path),'sha256':hashlib.sha256(read(path)).hexdigest()}
def constants(path):
 s=read(path);out={}
 for n in ast.parse(s).body:
  if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id.startswith('V13_'):
   try:out[n.targets[0].id]=ast.literal_eval(n.value)
   except ValueError:pass
 return out
def descriptors(value):
 out={}
 if type(value)is dict:
  if {'path','sha256'}<=set(value)and type(value['path'])is str and type(value['sha256'])is str:
   out[value['path']]=value['sha256']
  else:
   for v in value.values():out.update(descriptors(v))
 elif type(value)is list:
  for v in value:out.update(descriptors(v))
 return out
REDIRECTS={
 (str(R/'rocq/AguaLArenaPoolCopy0Loop.v'),'5bad3e10542268a6987daba1ef9b764848120fa87b06d6d1fc3dc94e49f29e3f'):str(E/'pool-copy0-loop-conversion-repair-source-v1/before/AguaLArenaPoolCopy0Loop.v'),
 (str(R/'rocq/AguaLArenaPoolCopy0.v'),'51671305ba1c9b5ea92a060a8461e0be228f1f1f839b5f25d3ea70dd1f6a564d'):str(E/'pool-copy0-v6-qed-factor-source-v1/before.v'),
 (str(R/'rocq/AguaLArenaNameStringPromotionPreparation.v'),'a7debe5c5dd6c16bbbd344cb089bb72ce6bd52c17e6045a00dec6a70964f0f4e'):str(E/'name-string-preparation-v7-syntax-candidate-v1/before.v')}
def identity(path):
 if path not in identities:
  s=Path(path).lstat();assert stat.S_ISREG(s.st_mode),path
  identities[path]={'size':s.st_size,'device':s.st_dev,'inode':s.st_ino,'mtime_ns':s.st_mtime_ns,'ctime_ns':s.st_ctime_ns}
 return identities[path]
def add(name,mapping,scope='runtime_required'):
 assert type(mapping)is dict
 before=set(consumed);raw_new=0
 for path,sha in sorted(mapping.items()):
  assert type(path)is str and path.startswith('/')and type(sha)is str and len(sha)==64
  if path in raw and raw[path]!=sha:raw_conflicts.append({'component':name,'path':path,'existing_sha256':raw[path],'incoming_sha256':sha})
  elif path not in raw:raw[path]=sha;raw_new+=1
  target=REDIRECTS.get((path,sha),path);assert target is not None
  if target!=path:translations.append({'component':name,'from':{'path':path,'sha256':sha},'to':{'path':target,'sha256':sha}})
  if target in consumed and consumed[target]!=sha:conflicts.append({'component':name,'path':target,'existing_sha256':consumed[target],'incoming_sha256':sha})
  elif target not in consumed:consumed[target]=sha
 new=sorted(set(consumed)-before)
 components.append({'name':name,'scope':scope,'declared_count':len(mapping),'new_physical_paths':len(new),'new_stat_bytes':sum(identity(p)['size']for p in new),'cumulative_count':len(consumed),'cumulative_stat_bytes':sum(v['size']for v in identities.values())})
def main():
 helper=E/'persistent-string-promotion-recovery-gate-source-v13/routes/recovery_operational_v13.draft03.py'
 migration=E/'persistent-string-promotion-recovery-gate-source-v13/migration/draft02/source_migration_v13.draft.py'
 # Read exact inherited Pool constants from source; no guessed historical route.
 s=read(helper).decode();tree=ast.parse(s)
 def literal(node):
  if isinstance(node,ast.Name)and node.id=='E':return str(E)
  if isinstance(node,ast.BinOp)and isinstance(node.op,ast.Add):return literal(node.left)+literal(node.right)
  return ast.literal_eval(node)
 vals={n.targets[0].id:literal(n.value)for n in tree.body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id in ('V11_POOL_CHECKED_OLD','V11_POOL_CHECKED_BEFORE')}
 REDIRECTS[(str(R/'rocq/AguaLArenaPoolCopy0.v'),vals['V11_POOL_CHECKED_OLD'])]=vals['V11_POOL_CHECKED_BEFORE']
 h=constants(helper);m=constants(migration)
 acceptance=ref(C/'persistent-string-promotion-final-boundary-review-root-actual-acceptance-v8.json');accepted=doc(acceptance)
 base_ref=accepted['independent_boundary_review'];baseline=doc(base_ref)
 assert base_ref['sha256']=='a1707173b322dc057dee04790928d80a53c824cba90b430bf61641cb07b44bed' and len(baseline['checked_files'])==13576 and baseline['actual_boundary_review_passed']is True
 baseline_literal_stat=sum(identity(p)['size']for p in baseline['checked_files'])
 identities.clear()
 add('prior_accepted_boundary13576',baseline['checked_files'])
 add('prior_acceptance_and_boundary_record',descriptors([acceptance,base_ref,accepted['capsule'],accepted['tool_terminal_collection']]))
 add('V13_helper_and_migration_sources',descriptors([ref(helper),ref(migration)]))
 add('V13_helper_closed_descriptor_constants',descriptors(h))
 add('V13_migration_closed_descriptor_constants',descriptors(m))
 a=h['V13_G7_ANCHORS']
 for key in ('root_source','source_peer','root_actual'):
  add('G7_'+key+'_checked_files',doc(a[key])['checked_files'])
 add('G7_final_preservation_peer_checked_files',doc(h['V13_HISTORY_STATIC_BINDINGS']['v7_independent_preservation_review'])['checked_files'])
 recipe=doc(a['recipe']);add('G7_recipe_declared_runner_inputs',recipe['exact_input_sha256'])
 preflight=doc(a['preflight']);add('G7_preflight_checked_inputs',preflight['checked_inputs'])
 retained_receipt={'path':str(E/'persistent-string-promotion-generation7-preservation-actual-v1/retained-attempt/receipt.json'),'sha256':a['receipt']['sha256']}
 receipt=doc(retained_receipt);add('G7_actual_archive_runner_inputs',receipt['inputs'])
 add('G7_actual_archive_five_raw_files',{h['V13_G7_ATTEMPT']+'/'+name:sha for name,sha in receipt['evidence_files'].items()})
 add('G7_actual_archive_four_outputs',receipt['outputs'])
 failed=doc(h['V13_FAILED_CONTROL_HISTORY']);rm=doc(h['V13_FAILED_RECEIPT_METADATA'])
 add('failed48634_118_native_receipts',descriptors(failed['command_receipts']))
 add('failed48634_118_retained_receipts',descriptors(failed['retained_command_receipts']))
 add('failed48634_956_declared_inputs',rm['declared_input_refs'])
 add('failed48634_589_declared_raw_files',rm['declared_raw_evidence_refs'])
 add('failed48634_control_history_metadata_descriptors',descriptors({k:failed[k]for k in ('prior_preflight','retained_preflight','failure_receipt_metadata','root_failure_metadata')}))
 promotion=doc(h['V13_HISTORY_STATIC_BINDINGS']['canonical_promotion'])
 add('canonical_promotion_current694_sources',descriptors(promotion['current_sources']))
 add('canonical_promotion_explicit_source_and_review_descriptors',descriptors({k:v for k,v in promotion.items()if k!='current_sources'}))
 plan=doc(m['V13_V8_PLAN']);add('V8_current694_plan_sources',{str(R/v['path']):v['sha256']for v in plan['modules'].values()})
 # This instrumented source-fixture map records raw() calls reached by actual
 # retained metadata using a fictional reader. It is declarations, not rehash evidence.
 fixture=doc(ref(E/'persistent-string-promotion-recovery-gate-source-v13/routes/final-source-checks.json'))
 add('retained_route_fixture_raw_request_union',fixture['fictional_raw_request_refs'])
 runtime_count=len(consumed);runtime_bytes=sum(identity(p)['size']for p in consumed)
 # Finite frozen author packet, explicitly separate from runtime obligations.
 author=doc(ref(E/'persistent-string-promotion-recovery-gate-source-v13/routes/source-manifest.json'))
 add('frozen_route_author_source_evidence_packet',author['files'],'conservative_future_source_review_context')
 add('frozen_route_manifest_freeze_dispatch',descriptors([ref(E/'persistent-string-promotion-recovery-gate-source-v13/routes'/n)for n in ('source-manifest.json','source-freeze.json','freeze-dispatch.json')]),'conservative_future_source_review_context')
 allbytes=sum(identity(p)['size']for p in consumed)
 for p,row in identities.items():
  s=Path(p).lstat();assert stat.S_ISREG(s.st_mode)and all(row[k]==v for k,v in [('size',s.st_size),('device',s.st_dev),('inode',s.st_ino),('mtime_ns',s.st_mtime_ns),('ctime_ns',s.st_ctime_ns)]),'changed stat during census '+p
 report={'schema':'promotion_v13_conservative_input_stat_census_v1','baseline_acceptance':acceptance,'baseline_boundary_review':base_ref,
  'baseline_historical_accepted_count':13576,'baseline_historical_accepted_bytes':1997588551,'baseline_current_literal_lstat_bytes':baseline_literal_stat,
  'baseline_historical_bytes_are_supplied_prior_acceptance_context_not_rehashed':True,
  'components':components,'runtime_required_count':runtime_count,'runtime_required_stat_bytes':runtime_bytes,
  'conservative_count_including_frozen_route_source_evidence':len(consumed),'conservative_stat_bytes_including_frozen_route_source_evidence':allbytes,
  'count_limit':16384,'aggregate_byte_limit':2**31,'per_leaf_byte_limit':2**28,
  'runtime_count_headroom':16384-runtime_count,'runtime_byte_headroom':2**31-runtime_bytes,
  'conservative_count_headroom':16384-len(consumed),'conservative_byte_headroom':2**31-allbytes,
  'raw_literal_conflicts':raw_conflicts,'exact_existing_historical_redirects_applied':translations,'physical_map_conflicts':conflicts,
  'required_physical_refs':dict(sorted(consumed.items())),'lstat_identities':dict(sorted(identities.items())),
  'metadata_source_files_read_and_hashed':checked,'maximum_stat_leaf_bytes':max(v['size']for v in identities.values()),
  'runtime_required_union_within_existing_caps':runtime_count<=16384 and runtime_bytes<=2**31 and not conflicts,
  'scope':'Conservative present helper/migration closure from accepted boundary, explicit recipe/review maps, retained receipt declarations, exact source-history descriptors. Frozen route source evidence is separately quantified. Future combined source reviews, capture/driver/writer source and actual outputs remain absent.',
  'native_payloads_opened_or_hashed':False,'physical_input_digest_match_verified':False,'physical_feasibility_accepted':False,'inputs_pruned':False,'caps_changed':False,
  'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
 rawout=(json.dumps(report,sort_keys=True,indent=2)+'\n').encode()
 with(H/'census.json').open('xb')as f:f.write(rawout)
 print(json.dumps({k:report[k]for k in ('runtime_required_count','runtime_required_stat_bytes','runtime_count_headroom','runtime_byte_headroom','conservative_count_including_frozen_route_source_evidence','conservative_stat_bytes_including_frozen_route_source_evidence','conservative_count_headroom','conservative_byte_headroom','runtime_required_union_within_existing_caps')},sort_keys=True))
 print(json.dumps({'sha256':hashlib.sha256(rawout).hexdigest(),'bytes':len(rawout),'raw_conflicts':len(raw_conflicts),'physical_conflicts':len(conflicts),'components':components},sort_keys=True))
if __name__=='__main__':main()
