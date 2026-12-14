"""Finite held-peer metadata and consumer-source audit; no900-leaf rehash."""
import ast,datetime,hashlib,json,math
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';O=E/'persistent-string-promotion-v14-combined-peer-held-v1';HERE=Path(__file__).parent
H=E/'persistent-string-promotion-v13-g7-coherent-route-source-v2';A=E/'persistent-string-promotion-v13-combined-map-sufficiency-source-audit-v1';G=E/'persistent-string-promotion-v13-g7-anchor-key-repair-source-v1';CP=H/'concrete-independent-v1'
future_peer=str(C/'persistent-string-promotion-recovery-independent-source-review-v14.json');future_root=str(C/'persistent-string-promotion-recovery-root-source-review-v14.json')
checks=[];observed={}
def check(v,label):
 if not v:raise AssertionError(label)
 checks.append(label)
def sha(b):return hashlib.sha256(b).hexdigest()
def strict(b):
 def pairs(items):
  d={}
  for k,v in items:
   if k in d:raise ValueError('duplicate key')
   d[k]=v
  return d
 def fail(x):raise ValueError('nonfinite')
 def number(x):
  n=float(x)
  if not math.isfinite(n):raise ValueError('nonfinite float')
  return n
 return json.loads(b,object_pairs_hook=pairs,parse_constant=fail,parse_float=number)
def read(p,h=None):
 b=Path(p).read_bytes();check(len(b)<=2*2**20,'finite source metadata bound '+str(p))
 if h is not None:check(sha(b)==h,'exact source metadata pin '+str(p))
 observed[str(p)]={'sha256':sha(b),'bytes':len(b)};return b
raw=read(O/'combined-peer.held.json','84dd7a0aa52e34116c5b3ada20ca52965c02149d2119d04c96521a8dd1086010');peer=strict(raw)
invraw=read(O/'source-hash-inventory.json','899fcf1c94d13b94b0682beba3b1c362020abe012bba698b15f1506386903ce4');inventory=strict(invraw)
provraw=read(O/'provenance.json','2e254dfad901f380158b76483cce7e64edd6da6c4d90d1e28216756693d42db8');provenance=strict(provraw)
toolraw=read(O/'source-review-tool-return.json','3e2dce9ab86a31b31bb47ba3fe102f82415f20fbcf941dd6230c3557195c4770');tool=strict(toolraw)
author=read(O/'review_sources.py')
expected_paths={'conditional_map_audit':A/'review.json','conditional_map_audit_manifest':A/'manifest.json','conditional_map_audit_freeze':A/'freeze.json','canonical_source_generation':E/'persistent-string-promotion-v13-g7-coherent-route-root-v1/generation.json','canonical_source_review':CP/'review.json','canonical_source_review_manifest':CP/'source-manifest.json','canonical_source_review_freeze':CP/'freeze.json','inherited_combined_root_review':C/'persistent-string-promotion-recovery-root-source-review-v13.json','inherited_combined_peer_review':C/'persistent-string-promotion-recovery-independent-source-review-v13.json','repair_source_candidate':G/'recovery_operational_v13.candidate.py','repair_source_manifest':G/'source-manifest.json','repair_source_freeze':G/'freeze.json','repair_independent_review':G/'independent-v1/final-review.json','repair_root_review':C/'persistent-string-promotion-v13-g7-anchor-key-repair-root-source-review-v1.json','component_recipe':H/'independent-v1/combined-runtime-component-recipe-v2.json','bounded_source_hash_inventory':O/'source-hash-inventory.json'}
check(set(peer)==set('schema reviewer recorded_utc source_review_passed blocking_findings checked_files scope offline_source_review_provenance execution_authorization runtime_admission proof_acceptance full_port_complete'.split()),'exact12 held peer fields')
check(peer['schema']=='persistent_string_promotion_recovery_independent_source_review_v13'and peer['reviewer']=='boundary_wrapper_recovery'and peer['source_review_passed']is True and peer['blocking_findings']==[],'held peer exact review role and successful source scope')
check(datetime.datetime.fromisoformat(peer['recorded_utc']).utcoffset()==datetime.timedelta(0),'held peer UTC recording')
check(peer['offline_source_review_provenance']==provenance and set(provenance)==set(expected_paths),'exact16 external offline provenance descriptors')
offline={}
for k,ref in provenance.items():
 check(type(ref)is dict and set(ref)=={'path','sha256'}and ref['path']==str(expected_paths[k])and len(ref['sha256'])==64 and all(c in '0123456789abcdef'for c in ref['sha256']),'closed expected offline descriptor '+k)
 b=invraw if k=='bounded_source_hash_inventory'else read(ref['path'],ref['sha256'])
 if ref['path'].endswith('.json'):offline[k]=strict(b)
component=offline['component_recipe']['component_resolved_content_pin_predictions'];pins=peer['checked_files']
check(type(pins)is dict and len(pins)==900 and pins==component,'held900 exactly matches all known component predictions')
check(future_peer not in pins and future_root not in pins and str(O/'combined-peer.held.json')not in pins,'no future peer/root/held-self map cycle')
check(offline['component_recipe']['pending_descriptors']==[{'path':future_peer,'sha256':None,'role':'current_combined_source_peer','required_observation':'actual immutable concrete peer bytes after source placement; no invented hash'}],'component peer remains exact historical four-field unresolved descriptor')
check(all(type(p)is str and str(Path(p))==p and p.startswith('/')and '\\'not in p and '..'not in Path(p).parts and type(h)is str and len(h)==64 and all(c in '0123456789abcdef'for c in h)for p,h in pins.items()),'closed canonical900 path/hash values')
check({p:d['sha256']for p,d in inventory['checked_files'].items()}==pins and len(inventory['checked_files'])==inventory['checked_file_count']==900,'source inventory map exactly held900')
check(all(set(d)=={'sha256','bytes'}and type(d['bytes'])is int and 0<=d['bytes']<=16*2**20 for d in inventory['checked_files'].values()),'bounded exact source inventory leaf descriptors')
check(sum(d['bytes']for d in inventory['checked_files'].values())==inventory['checked_file_bytes']==31172420,'inventory exact total31172420B below64MiB')
check(set(inventory['suffix_counts'])<={'.v','.py','.json','.md','.txt'}and sum(inventory['suffix_counts'].values())==900,'inventory ordinary source/metadata suffix count')
check(inventory['current_module_source_count']==694 and inventory['current_module_source_bytes_authenticated']is True,'inventory reports complete current694 source authentication')
for label,obj in [('peer',peer),('inventory',inventory)]:
 for k in ['execution_authorization','runtime_admission','proof_acceptance','full_port_complete']:check(obj[k]is False,'no operational/proof authority '+label+' '+k)
scope=peer['scope']
for k in ['canonical_peer_or_root_placed_by_this_review','MAT9_finalized_or_reviewed','actual_current_capture_performed','final_U_or_phase_budget_fit_established','runtime_or_proof_sources_executed','proof_binary_or_archive_read','physical_SC_capture_or_current_identity_or_absence_authority']:check(scope[k]is False,'explicit held limitation '+k)
for k in ['current694_source_bytes_authenticated','all_old15721_physical_selection_pairs_must_remain','old378_extra_pairs_retained_in_old_SC_declaration','original583_and577reuse117fresh_obligations_unchanged','full_historical_and_representation_obligations_unchanged','final_boundary_source_clearance_map_is_separate','new_repair_provenance_five_stay_offline']:check(scope[k]is True,'explicit retained obligation '+k)
check(scope['source_file_count_authenticated']==900 and scope['separate_historical_map_counts']==[30,61,986]and scope['separate_post_capture_map_counts']==[41,45],'scope exact known source count and independent historical/post map counts')
check('source_inputs_physically_rehashed'not in peer and 'source_inputs_physically_rehashed'not in scope,'old892 physical rehash claim not copied')
for k in ['repair_source_candidate','repair_source_manifest','repair_source_freeze','repair_independent_review','repair_root_review']:check(provenance[k]['path']not in pins,'new repair provenance stays offline '+k)
check(all(ref['path']not in {future_peer,future_root,str(O/'combined-peer.held.json')}and not ref['path'].startswith(str(HERE)+'/')for ref in provenance.values()),'offline provenance excludes future/self/this review dependency cycle')
check(all(p not in {future_peer,future_root,str(O/'combined-peer.held.json')}and not p.startswith(str(HERE)+'/')for p in inventory['source_review_inputs']),'inventory prior inputs exclude future/self/this review cycles')
concrete=offline['canonical_source_review'];generation=offline['canonical_source_generation'];audit=offline['conditional_map_audit']
check(concrete['source_placement_review_passed']is True and concrete['blocking_findings']==[] and concrete['all_actual_held_and_rederived_bytes_equal']is True,'authenticated concrete source review retained')
check(generation['actual_source_files_written']==4 and generation['actual_source_bytes_written']==751528 and {p:d['sha256']for p,d in generation['actual_outputs'].items()}==concrete['checked_files'],'actual four source generation/review join')
check(inventory['canonical_four']==concrete['actual_source_outputs_read']and all(pins.get(p)==h for p,h in concrete['checked_files'].items()),'all concrete canonical4 pins included exactly in900')
check(audit['audit_passed']is True and audit['blocking_findings']==[] and audit['additional_pairs_required_in_new_combined_map_by_audited_readers']=={} and audit['conditional_combined_map_count']==901,'conditional map audit exact no additional combined-pair finding')
check(audit['old_root_extras']['count']==378 and audit['old_root_extras']['all_retained_in_old_SC']is True,'old378 retention is authenticated prior audit claim')
check(set(tool)=={'chunk_id','wall_time_seconds','exit_code','original_token_count','output'}and tool['chunk_id']=='966888'and type(tool['exit_code'])is int and tool['exit_code']==0,'actual source review tool return966888 exit0')
emitted=strict(tool['output'].encode());check(emitted['held_peer']=={'path':str(O/'combined-peer.held.json'),'sha256':sha(raw),'bytes':138114}and emitted['source_inventory']==provenance['bounded_source_hash_inventory'],'actual emitted held/inventory descriptors join')
check(emitted['checked_files']==900 and emitted['source_bytes']==31172420 and emitted['current_modules']==694 and emitted['source_checks']==22202 and inventory['source_checks_passed']==22201,'actual source observation counts with final provenance assertion accounted')
check(emitted['canonical_target_writes']is False and emitted['runtime_admission']is False and emitted['full_port_complete']is False,'actual source review tool output disclaims runtime/target authority')
# Static inspection only: no author or operational source is imported/executed.
guard=read(H/'held/guard-v14.py','d9288a54217e0493e74eff9fb9ee9c27ec4c5fa0d141c1913ac8476afaf8e68e');mat=read(E/'persistent-string-promotion-boundary-builder-source-v8/materialize_boundary.py','5e57cfd017a212e448e2d70c8f790d5b974ad71d410ffb977aa7699554cd3e71')
recovery=read(H/'held/recovery_operational_v14.py','ce4f8d19603a8aebec602285b1224641dd70be29910693455839c80b878005bd')
def funcs(b):return {n.name:n for n in ast.parse(b).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
def segment(b,n):return ast.get_source_segment(b.decode(),n)
gd=funcs(guard);md=funcs(mat);rd=funcs(recovery);ad=funcs(author)
g=segment(guard,gd['v7_source_authority']);m=segment(mat,md['source_closure'])
check("peer=bound.descriptor(gate['source_peer_review'])"in g and "peer['proof_acceptance']is False and peer['full_port_complete']is False"in g,'guard authenticates peer descriptor and false acceptance flags')
check("false(root);false(peer)"in m and "root['independent_source_review']==ref('source_peer')"in m,'MAT joins exact source peer and false acceptance flags')
check("memory.map(root['checked_files'])"in m and "peer['checked_files']"not in m and "peer['checked_files']"not in g,'direct consumers expand root map, not combined peer nested checked map')
check(all(b'offline_source_review_provenance'not in b for b in [guard,mat,recovery]),'offline provenance field absent from inspected operational consumers')
check('source_inputs_physically_rehashed'not in g and 'source_inputs_physically_rehashed'not in m,'no inspected consumer requires inherited892 observation field')
at=ast.parse(author);calls=[n for n in ast.walk(at)if isinstance(n,ast.Call)]
check(not any(isinstance(n.func,ast.Name)and n.func.id in {'exec','eval','__import__'}for n in calls),'author source does not execute/import operational source dynamically')
check('f.read(LIMIT + 1)'in segment(author,ad['raw'])and 'identity(opened) == identity(os.fstat(fd))'in segment(author,ad['raw'])and "b.decode('utf-8')"in segment(author,ad['raw']),'author reader bounded UTF8 source hashes with leaf identity checks')
check('os.O_RDONLY | os.O_NOFOLLOW'in segment(author,ad['raw'])and "p.open('xb')"in segment(author,ad['write']),'author opens bounded source leaves nofollow and writes held outputs exclusively')
check({n.args[0].value for n in calls if isinstance(n.func,ast.Name)and n.func.id=='write'and n.args and isinstance(n.args[0],ast.Constant)}=={'source-hash-inventory.json','combined-peer.held.json','provenance.json'},'author only three fixed held output filenames')
citations={}
for path,b,defs,names in [(H/'held/guard-v14.py',guard,gd,['v7_source_authority']),(E/'persistent-string-promotion-boundary-builder-source-v8/materialize_boundary.py',mat,md,['false','source_closure']),(H/'held/recovery_operational_v14.py',recovery,rd,['validate']),(O/'review_sources.py',author,ad,['inspect','raw','write'])]:
 for n in names:citations[str(path)+':'+n]={'line':defs[n].lineno,'end_line':defs[n].end_lineno,'body_sha256':sha(segment(b,defs[n]).encode())}
report={'schema':'independent_v14_combined_peer_held_review_v1','source_review_passed':True,'blocking_findings':[],'selected_held_peer':{'path':str(O/'combined-peer.held.json'),'sha256':sha(raw),'bytes':len(raw)},'checked_source_metadata':observed,'check_count':len(checks),'checks':checks,'preserved_harness_failure':{'source':'review.py','tool_return':'review-attempt01-tool-return.json','chunk':'fd4cc7','cause':'Pending-descriptor fixture omitted two real schema keys; review-v2.py asserts the exact four-field schema. Held candidate and inventory unchanged.'},'consumer_citations':citations,'combined_peer_exact_field_count':12,'known_runtime_checked_map_count':900,'future_root_adds_exact_actual_peer_digest_for901':True,'offline_provenance_descriptor_count':16,'consumer_compatibility_scope':'Current guard and MAT combined-peer descriptor/flag consumers; recovery closed gate structure. Historical generation peers and final-boundary reviewer have separate source authority schemas/maps.','consumer_offline_provenance_expansion':False,'source_inventory_authentication_scope':'Parent actual bounded900 UTF8 source/metadata observation authenticated by exact inventory and tool return; this review does not repeat900 leaf reads.','source_inventory_recorded_file_count':900,'source_inventory_recorded_bytes':31172420,'source_inventory_recorded_current_modules':694,'source_observation_is_SC_capture_or_current_identity_authority':False,'held_peer_self_or_future_root_hash_cycle':False,'old892_physical_rehash_claim_copied':False,'root_or_canonical_peer_placed_by_this_review':False,'actual_guard_outer_MAT_provider_executed':False,'actual900_source_scan_repeated':False,'proof_archive_or_binary_payload_read':False,'future_root_peer_targets_probed':False,'scope_limits':['Exact held peer source review and conserved-consumer compatibility only; root alone may decide later canonical placement and issue its separate closed10-field901-map source clearance.','Actual source hashes are a bounded source-byte observation, not a physical SC/payload capture or current identity/absence attestation.','The old378 extra pairs and full old15721 selection must remain; separate historical30/61/986, post41/45 and final-boundary clearance obligations remain unchanged.','No MAT9 finalization, full U/phase-budget fit, runtime or proof acceptance is established.'],'execution_authorization':False,'runtime_admission':False,'proof_acceptance':False,'full_port_complete':False}
out=(json.dumps(report,indent=2,sort_keys=True)+'\n').encode()
with(HERE/'review.json').open('xb')as f:f.write(out)
print(json.dumps({'checks':len(checks),'review':{'path':str(HERE/'review.json'),'sha256':sha(out),'bytes':len(out)},'held_peer_sha256':sha(raw),'known_map_count':900,'operational_source_executed':False,'full_port_complete':False},sort_keys=True))
