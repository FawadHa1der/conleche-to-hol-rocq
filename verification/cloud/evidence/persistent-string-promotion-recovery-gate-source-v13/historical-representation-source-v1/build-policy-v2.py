"""Source-only fixed-policy renderer. Reads bounded source/JSON, never payloads."""
import ast,hashlib,json,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-recovery-gate-source-v13/historical-representation-source-v1'
checked={}
def read(path,sha256):
 p=Path(path);s=p.lstat();assert p.is_relative_to(C)and stat.S_ISREG(s.st_mode)and s.st_size<=16*2**20
 b=p.read_bytes();assert hashlib.sha256(b).hexdigest()==sha256;checked[str(p)]=sha256;return b
def doc(ref):return json.loads(read(**ref))
def canon(v):return json.dumps(v,sort_keys=True,separators=(',',':'),allow_nan=False).encode()
def main():
 design_ref={'path':str(E/'persistent-string-promotion-recovery-gate-source-v13/routes/hol-parts-combined-design-v1/report.json'),'sha256':'36e037f24daee178ba386f0cf86f3fea40839fd84672fc64827f61d97993c64f'}
 design=doc(design_ref);projection=doc({k:design['physical_projection'][k]for k in ('path','sha256')});g7=doc(design['G7_digest_only_design'])
 selected=doc({k:g7['selection'][k]for k in ('path','sha256')})['selected_logical_obligations'];pre=doc(g7['preliminary_inventory_design'])
 helper_ref={'path':str(E/'persistent-string-promotion-recovery-gate-source-v13/routes/recovery_operational_v13.draft03.py'),'sha256':'101d3facab7193a1fa7af0dd04b32071ffef27af36b83ad5dd56221698ea16b6'}
 tree=ast.parse(read(**helper_ref));v={n.targets[0].id:ast.literal_eval(n.value)for n in tree.body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id in ('V13_G7_ANCHORS','V13_FAILED_RECEIPT_METADATA','V13_HISTORY_STATIC_BINDINGS')}
 a=v['V13_G7_ANCHORS'];failed=doc(v['V13_FAILED_RECEIPT_METADATA'])
 source_root=doc(a['root_source']);source_peer=doc(a['source_peer']);root_actual=doc(a['root_actual'])
 peer_ref=v['V13_HISTORY_STATIC_BINDINGS']['v7_independent_preservation_review'];peer=doc(peer_ref)
 retained={'path':str(E/'persistent-string-promotion-generation7-preservation-actual-v1/retained-attempt/receipt.json'),'sha256':a['receipt']['sha256']};receipt=doc(retained)
 recipe=doc(a['recipe']);preflight=doc(a['preflight']);derived={}
 def merge(mapping):
  for p,h in mapping.items():assert p not in derived or derived[p]==h;derived[p]=h
 merge(preflight['checked_inputs']);merge(recipe['exact_input_sha256'])
 merge({a[k]['path']:a[k]['sha256']for k in ('root_source','launcher','launch_start','preflight')})
 group_path=str(E/'persistent-string-promotion-generation7-preservation-actual-v1/group-absence.json');merge({group_path:receipt['inputs'][group_path]})
 assert derived==receipt['inputs']and len(derived)==3218
 specifications=[
  ('failed48634.declared_inputs',v['V13_FAILED_RECEIPT_METADATA'],'declared_input_refs',failed['declared_input_refs']),
  ('failed48634.declared_raw',v['V13_FAILED_RECEIPT_METADATA'],'declared_raw_evidence_refs',failed['declared_raw_evidence_refs']),
  ('archive87576.source_root_checked',a['root_source'],'checked_files',source_root['checked_files']),
  ('archive87576.source_peer_checked',a['source_peer'],'checked_files',source_peer['checked_files']),
  ('archive87576.root_actual_checked',a['root_actual'],'checked_files',root_actual['checked_files']),
  ('archive87576.expected_inputs',a['receipt'],'inputs',derived),
  ('failed48634.final_peer_checked',peer_ref,'checked_files',peer['checked_files'])]
 contexts={tag:{'source_record':source,'source_field':field,'logical_map_canonical_sha256':hashlib.sha256(canon(mapping)).hexdigest(),'logical_map_entry_count':len(mapping),'selected_paths':[p for p in sorted(selected)if mapping.get(p)==selected[p]['sha256']]}for tag,source,field,mapping in specifications}
 contexts['archive87576.expected_inputs']['derived_union_authority']={'recipe':a['recipe'],'preflight':a['preflight'],'root_source':a['root_source'],'launcher':a['launcher'],'launch_start':a['launch_start'],'group_absence':{'path':group_path,'sha256':receipt['inputs'][group_path]},'rule':'preflight.checked_inputs union recipe.exact_input_sha256 union exact root/launcher/start/preflight/group-absence descriptors; conflicts refuse','expected_union_count':3218}
 capsule_ref={'path':str(E/'hol-remaining100-completed-audit-post-capture-actual-v1/post-inputs.json'),'sha256':'10606ed8a632e6ac9159040b5cc6dc43c2d13303f1033aa15f11c159e552b052'}
 capsule=doc(capsule_ref);observation_ref=capsule['refs']['root_evidence_observation'];observation=doc(observation_ref)
 captured={**observation['input_refs'],observation_ref['path']:observation_ref['sha256']}
 failed_whole=str(E/'hol-completed-audit-failure-preserved-v1/whole-failed-audit-generation.tar.gz')
 assert captured[failed_whole]=='3e62f0f380a44b589d97eaeda668bc93a43680ea64d670eb77d7d5ddd169aa05'
 policy={'schema':'promotion_v13_closed_historical_representation_policy_v1','status':'HELD_SOURCE_ONLY','execution_authorization':False,'proof_acceptance':False,'full_port_complete':False,
  'physical_limits':{'max_files':16384,'max_leaf_bytes':256*2**20,'max_total_bytes':2**31},
  'provider_budget':{'permanent_index_reserve_bytes':16*2**20,'operation_work_reserve_bytes':48*2**20,'max_metadata_result_bytes':2**20,'one_active_derived_whole_only':True,'shared_poison_retains_buffer_and_charge':True},
  'required_physical_base':projection['physical_input_refs'],'physical_base_source':design['physical_projection'],
  'whole_witness_operation_tags':['historical.checked_map','retained_guard.file','materializer.historical_map'],
  'whole_representations':{x['whole_logical_obligation']['path']:{'whole':x['whole_logical_obligation'],'parts':x['ordered_physical_parts'],'preservation_manifest':x['preservation_manifest'],'parts_manifest':x['parts_manifest'],'independent_verification':x['independent_verification']}for x in design['closed_two_whole_aliases']},
  'fixed_post_replay':{'source':{'path':str(E/'hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py'),'sha256':'35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3'},'whole_path':str(E/'hol-completed-audit-failure-preserved-v1/whole-failed-audit-generation.tar.gz'),'operation_tag':'fixed_post.validate.35d7.failed_HOL','expected_result_schema':'hol_remaining100_completed_audit_post_validation_result_v2','arbitrary_callback_permitted':False,'capsule_ref':capsule_ref,'capsule_canonical_sha256':hashlib.sha256(canon(capsule)).hexdigest(),'logical_captured_map_canonical_sha256':hashlib.sha256(canon(captured)).hexdigest(),'logical_captured_map_count':len(captured),'root_observation':observation_ref},
  'G7':{'archive':pre['archive'],'inventory_before':pre['inventory_before'],'inventory_after':pre['inventory_after'],'manifest':pre['archive_manifest'],'final_preservation':pre['accepted_final_preservation'],'root_actual':pre['accepted_root_actual'],'peer_actual':pre['accepted_independent_preservation'],
        'stream_policy':{'archive_sha256':pre['archive']['sha256'],'archive_bytes':pre['archive']['bytes'],'expected_inventory_members':13392,'regular_bytes':165896578,'exact_end_padding':4096,'max_uncompressed_bytes':256*2**20},
        'verifier_source':None,'selected_logical_obligations':{p:{k:x[k]for k in ('sha256','bytes','member')}for p,x in selected.items()},'map_contexts':contexts,'raw_or_doc_member_provider_permitted':False},
  'current694_and_ORIGINAL583_origin_substitution_permitted':False,'current_filesystem_identity_for_logical_whole_permitted':False,
  'source_design_references':{'combined_projection':design_ref,'G7_digest_design':design['G7_digest_only_design'],'unchanged_helper':helper_ref},
  'scope':'Only two exact HOL historical representations and selected G7 ignored-return digest obligations. No current-state/origin or runtime acceptance. Final complete physical selection and phase allocation bounds remain required.'}
 raw=(json.dumps(policy,sort_keys=True,indent=2)+'\n').encode();assert len(raw)<8*2**20
 p=H/'fixed-policy.pending-v2.json'
 with p.open('xb')as f:f.write(raw)
 record={'schema':'promotion_v13_historical_policy_source_derivation_v1','policy':{'path':str(p),'sha256':hashlib.sha256(raw).hexdigest()},'metadata_source_reads':checked,'map_contexts':contexts,'verifier_pending':True,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
 with(H/'policy-derivation-v2.json').open('xb')as f:f.write((json.dumps(record,sort_keys=True,indent=2)+'\n').encode())
 print(json.dumps({'policy':record['policy'],'bytes':len(raw),'map_tags':{k:{x:v[x]for x in ('logical_map_canonical_sha256','logical_map_entry_count','source_record','source_field')}for k,v in contexts.items()},'full_port_complete':False},sort_keys=True))
if __name__=='__main__':main()
