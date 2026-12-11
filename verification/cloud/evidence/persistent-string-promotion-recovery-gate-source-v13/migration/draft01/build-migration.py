"""Append a held Preparation-only migration to frozen V12; no target execution."""
import ast,hashlib,json,pprint
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';D=Path(__file__).parent;H=D.parent.parent
sha=lambda b:hashlib.sha256(b).hexdigest()
def read(p,h=None):
 p=Path(p);assert p.is_relative_to(C)and p.stat().st_size<=16*2**20;b=p.read_bytes();assert h is None or sha(b)==h;return b
def part(s,name):
 nodes=[n for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))and n.name==name];assert len(nodes)==1,name;return ast.get_source_segment(s,nodes[0])
def change(s,a,b,n=1):assert s.count(a)==n,(a,s.count(a),n);return s.replace(a,b)
params=json.loads(read(H/'draft01/PARAMETERS.pending.json','03a8d23442e91281a063bed9d4cc4498ed20dc8743ef803f6aa3e4664c362384'))
old=read(params['baseline']['migration']['path'],params['baseline']['migration']['sha256']).decode()
promotion_source=read(E/'name-string-preparation-v7-canonical-promotion-v1/promote.py','3d265ce79464b004f749e4f8414df662bbca95cfb981156939a21b9847c8e17a').decode()
assigns=[n for n in ast.walk(ast.parse(promotion_source))if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id=='record'];assert len(assigns)==1 and isinstance(assigns[0].value,ast.Dict)
promotion_fields=sorted(ast.literal_eval(k)for k in assigns[0].value.keys);assert len(promotion_fields)==len(set(promotion_fields))
root=json.loads(read(params['static_provenance']['v7_root_actual_review']['path'],params['static_provenance']['v7_root_actual_review']['sha256']))
recipe=json.loads(read(params['current_v8_selection']['recipe']['path'],params['current_v8_selection']['recipe']['sha256']))
candidate_root=json.loads(read(params['current_v8_selection']['syntax_root_source_review']['path'],params['current_v8_selection']['syntax_root_source_review']['sha256']))
constants={
 'V13_STATUS':'HELD_PENDING_STATIC_BINDINGS',
 'V13_STATIC_PROVENANCE':params['static_provenance'],
 'V13_PREP_SOURCE':params['canonical_source_path'],'V13_PREP_OLD':params['old_sha256'],'V13_PREP_NEW':params['candidate_sha256'],
 'V13_PREP_BEFORE':params['current_v8_selection']['retained_before']['path'],'V13_PREP_CANDIDATE':params['current_v8_selection']['candidate']['path'],
 'V13_PREP_FAILED_SOURCE':'/workspace/.proof-native/linux-persistent-string-promotion-v7/AguaLArenaNameStringPromotionPreparation.v',
 'V13_PREP_MANIFEST':params['static_provenance']['v7_whole_generation_manifest']['path'],
 'V13_ARCHIVE':root['archive'],'V13_G7_TERMINAL_VARIANT':root['terminal_validation_variant'],
 'V13_PROMOTION_FIELDS':promotion_fields,
 'V13_FAILED_COLLECTION':{'path':str(E/'persistent-string-promotion-gate-materialization-root-launch-v8/guard-tool-terminal-collection.json'),'sha256':'643ff19e23a3d5dbabba2bb15e5cba1459640848de09fa627b0acbc22be7968c'},
 'V13_FROZEN_V12':params['baseline']['plan'],'V13_V8_RECIPE':params['current_v8_selection']['recipe'],
 'V13_V8_PLAN':params['current_v8_selection']['plan'],'V13_V8_PINS':params['current_v8_selection']['pins'],
 'V13_V8_SOURCE_PEER':params['current_v8_selection']['source_peer'],'V13_CANDIDATE_ROOT_SOURCE':params['current_v8_selection']['syntax_root_source_review'],
 'V13_CANDIDATE_PEER_SOURCE':candidate_root['independent_review'],'V13_INERT_V8_ANCHORS':recipe['actual_anchors']}
assert len(constants['V13_INERT_V8_ANCHORS'])==11 and all(v is None for v in constants['V13_INERT_V8_ANCHORS'].values())
def common(s):return s.replace('V12','V13').replace('v12','v13').replace('V13_POOL_','V13_PREP_')
view=common(part(old,'V12PoolHistoricalSourceView')).replace('V13PoolHistoricalSourceView','V13PreparationHistoricalSourceView').replace('v13_pool_historical_source_provenance_v1','v13_preparation_historical_source_provenance_v1').replace('V13 Pool','V13 Preparation')
provenance=common(part(old,'_v12_pool_provenance')).replace('_v13_pool_provenance','_v13_preparation_provenance').replace('v13_pool_historical_source_provenance_v1','v13_preparation_historical_source_provenance_v1').replace('V13 Pool','V13 Preparation').replace('70628','48634').replace('115','118').replace('failed_generation_preservation_v6','failed_generation_preservation_v7').replace('AguaLArenaPoolCopy0.v','AguaLArenaNameStringPromotionPreparation.v').replace('failed V6','failed V7').replace('whole V6','whole V7')
current=common(part(old,'v12_current_plan')).replace('promotion_v7_recovery_source_plan_v1','promotion_v8_recovery_source_plan_v1').replace('fixed V7 recipe','fixed V8 recipe')
core=common(part(old,'_v12_verify_current_recipe'))
core=change(core,'new_pool_provenance):','new_pool_provenance, preparation_provenance):')
core=core.replace('V13_FROZEN_V11','V13_FROZEN_V12').replace('V13_V7_RECIPE','V13_V8_RECIPE').replace('V13_INERT_V7_ANCHORS','V13_INERT_V8_ANCHORS')
core=change(core,"    # Outer5167 view changes only historical V6 Pool reads. The unchanged\n    # V11 verifier retains its own31b and original Loop historical selectors.\n    prior,old_recipe=v11_verify_current_recipe(\n        V13PoolHistoricalSourceView(snapshot,'snapshot',new_pool_provenance),\n        old_recovery,historical,loop_provenance,pool_provenance)","    # Only old Preparation reads are redirected. Frozen V12 retains its\n    # existing Pool5167/31b and Loop historical source selectors.\n    prior,old_recipe=v12_verify_current_recipe(\n        V13PreparationHistoricalSourceView(snapshot,'snapshot',preparation_provenance),\n        old_recovery,historical,loop_provenance,pool_provenance,new_pool_provenance)")
core=core.replace('promotion_v7_recovery_source_plan_v1','promotion_v8_recovery_source_plan_v1').replace('promotion_v7_inert_recipe_v1','promotion_v8_inert_recipe_v1').replace('promotion_v7_source_delta_v1','promotion_v8_source_delta_v1').replace('promotion_v7_pending_source_substitution_v1','promotion_v8_pending_source_substitution_v1')
core=core.replace('inert_pending_V6_preservation_canonical_promotion_and_fresh_dispatch','inert_pending_whole_V7_preservation_root_canonical_promotion_and_fresh_dispatch')
core=core.replace('linux-persistent-string-promotion-v7','linux-persistent-string-promotion-v8').replace('cloud-bootstrap/persistent-string-promotion-v7.log','cloud-bootstrap/persistent-string-promotion-v8.log').replace('persistent-string-promotion-actual-launch-v7','persistent-string-promotion-actual-launch-v8').replace('persistent-string-promotion-boundary-bindings-v7','persistent-string-promotion-boundary-bindings-v8')
core=core.replace("'AguaLArenaPoolCopy0'","'AguaLArenaNameStringPromotionPreparation'").replace('one exact Pool delta','one exact Preparation delta').replace('exact V7 recipe selection','exact V8 recipe selection').replace('V13 V7 schema','V13 V8 schema').replace('unused V7 destinations','unused V8 destinations')
core=change(core,"'failed_v5_generation_reusable_or_accepted','failed_v6_generation_reusable_or_accepted',","'failed_v5_generation_reusable_or_accepted','failed_v6_generation_reusable_or_accepted',\n                'failed_v7_generation_reusable_or_accepted','diagnostic_artifacts_reusable_or_accepted',")
core=change(core,"delta['new_source_sha256']==V13_PREP_NEW and delta['unchanged_Loop_sha256']==V10_NEW_SHA and","delta['new_source_sha256']==V13_PREP_NEW and delta['unchanged_Loop_sha256']==V10_NEW_SHA and\n            delta['unchanged_PoolCopy0_sha256']==V12_POOL_NEW and")
core=change(core,"old_pins['AguaLArenaPoolCopy0Loop']==V10_NEW_SHA and","old_pins['AguaLArenaPoolCopy0Loop']==V10_NEW_SHA and old_pins['AguaLArenaPoolCopy0']==V12_POOL_NEW and")
core=change(core,"'failed_v4_artifacts_reusable','failed_v5_artifacts_reusable','failed_v6_artifacts_reusable','proof_acceptance','full_port_complete'):","'failed_v4_artifacts_reusable','failed_v5_artifacts_reusable','failed_v6_artifacts_reusable',\n                'failed_v7_artifacts_reusable','diagnostic_artifacts_reusable','proof_acceptance','full_port_complete'):")
core=change(core,"    for key in ('canonical_promoted','current_canonical_matches_candidate_pins','execution_authorization','proof_acceptance','full_port_complete','ready'):","    require(pending['whole_failed_v7_preservation_pending']is True and pending['root_canonical_promotion_pending']is True and\n            same_json(pending['root_syntax_source_review'],V13_CANDIDATE_ROOT_SOURCE) and\n            same_json(pending['independent_syntax_source_review'],V13_CANDIDATE_PEER_SOURCE),\n            'V13 frozen pending metadata remains historical; actual promotion is separately bound')\n    for key in ('canonical_promoted','current_canonical_matches_candidate_pins','execution_authorization','proof_acceptance','full_port_complete','ready'):")
public='''def v13_preparation_provenance(reader,history):
    v13_static_provenance(reader)
    result=_v13_preparation_provenance(reader,history)
    require(same_json(result['manifest'],V13_STATIC_PROVENANCE['v7_whole_generation_manifest']),
            'V13 history must bind the same completed G7 preservation')
    return result

def v13_verify_current_recipe(snapshot,recovery,historical,loop_provenance,pool_provenance,new_pool_provenance,preparation_provenance):
    v13_static_provenance(snapshot)
    require(same_json(preparation_provenance['manifest'],V13_STATIC_PROVENANCE['v7_whole_generation_manifest']),
            'V13 current recipe requires exact Preparation archive provenance')
    return _v13_verify_current_recipe(snapshot,recovery,historical,loop_provenance,pool_provenance,new_pool_provenance,preparation_provenance)
'''
suffix='\n\n# Additive held V13 Preparation-only source migration.\n'+''.join(k+' = '+pprint.pformat(v,sort_dicts=True,width=110)+'\n'for k,v in constants.items())+'\n\n'+'\n\n'.join([core,provenance,view,current,public,read(D/'static_provenance.py.txt').decode()])+'\n'
result=old+suffix;ast.parse(result)
def defs(s):return {n.name:ast.get_source_segment(s,n)for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
a,b=defs(old),defs(result);assert len(a)==24 and all(b[k]==v for k,v in a.items())and result.startswith(old)
assert set(b)-set(a)=={'_v13_verify_current_recipe','_v13_preparation_provenance','V13PreparationHistoricalSourceView','v13_current_plan','v13_require_activation','v13_preparation_provenance','v13_verify_current_recipe','v13_static_provenance'}
out=D/'source_migration_v13.draft.py';data=result.encode()
with out.open('xb')as f:f.write(data)
report={'schema':'persistent_string_promotion_v13_held_migration_generation_v1','source':{'path':str(out),'sha256':sha(data)},'baseline':params['baseline']['migration'],'pending_parameters':{'path':str(H/'draft01/PARAMETERS.pending.json'),'sha256':'03a8d23442e91281a063bed9d4cc4498ed20dc8743ef803f6aa3e4664c362384'},'promotion_source_interface':{'path':str(E/'name-string-preparation-v7-canonical-promotion-v1/promote.py'),'sha256':'3d265ce79464b004f749e4f8414df662bbca95cfb981156939a21b9847c8e17a'},'old24_definitions_byte_identical':True,'entire_v12_prefix_byte_identical':True,'added_definitions':sorted(set(b)-set(a)),'static_bindings_pending':True,'source_review_passed':False,'target_source_executed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
with(D/'source-generation.json').open('x')as f:json.dump(report,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps(report,sort_keys=True))
