"""Freeze the prepared, unexecuted V13 integration generator and measured capacity hold."""
import hashlib,json,pathlib
R=pathlib.Path('/workspace/conleche-to-hol-rocq');H=R/'verification/cloud/evidence/persistent-string-promotion-recovery-gate-source-v13';I=H/'integration'
def ref(p,expect=None):
 b=p.read_bytes();assert len(b)<=16*2**20; h=hashlib.sha256(b).hexdigest();assert expect is None or h==expect
 return {'path':str(p),'sha256':h}
c=ref(H/'routes/count-census-v1/census.json','381f29f89ecc47bcdea55133518503590e88419269b0466b4ec32d9e8e45df28')
x=json.loads(pathlib.Path(c['path']).read_bytes())
assert len(x['required_physical_refs'])==len(x['lstat_identities'])==16841
assert sum(v['size']for v in x['lstat_identities'].values())==2152386868
assert x['runtime_required_count']==16806 and x['runtime_required_stat_bytes']==2136821349
assert x['physical_map_conflicts']==[] and x['caps_changed']is False and x['inputs_pruned']is False
v={'schema':'persistent_string_promotion_v13_integration_capacity_hold_v1','generator':ref(I/'build-combined-source.py'),'generator_executed':False,'selected_migration':ref(H/'migration/draft02/source_migration_v13.draft.py','b62997ab33ec7ed605cad3a560cb333ec1b6e4e6e6c0c6688e4acdcbfd46f3ed'),'selected_helper':ref(H/'routes/recovery_operational_v13.draft03.py','101d3facab7193a1fa7af0dd04b32071ffef27af36b83ad5dd56221698ea16b6'),'census':c,'count_limit':16384,'aggregate_byte_limit':2*2**30,'per_leaf_byte_limit':256*2**20,'present_required_count':16806,'present_required_stat_bytes':2136821349,'with_frozen_route_evidence_count':16841,'with_frozen_route_evidence_stat_bytes':2152386868,'final_sources_and_reviews_not_yet_included':True,'source_correspondence_work_continues':True,'capacity_changes_authorized_by_this_record':False,'constraints_changed':False,'inputs_pruned':False,'runtime_feasible':False,'source_review_passed':False,'actual_capture_performed':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
out=I/'capacity-hold.json'
with out.open('xb')as f:f.write((json.dumps(v,indent=2,sort_keys=True)+'\n').encode())
print(json.dumps({'capacity_hold':ref(out),'generator':v['generator']},sort_keys=True))
