"""Derive additive V12 migration from frozen V11; source/metadata only."""
import ast,hashlib,json,re,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=Path(__file__).parent;P=H.parent
checked={}
def raw(p,h=None):
 p=Path(p);assert p.is_relative_to(C) and p.suffix in ('.json','.py','.md'),str(p)
 b=p.read_bytes();s=hashlib.sha256(b).hexdigest();assert h is None or h==s,(str(p),h,s)
 checked[str(p)]=s;return b
def doc(p,h=None):return json.loads(raw(p,h))
def ref(p,h=None):
 b=raw(p,h);return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest()}
def part(s,n):
 nodes=[x for x in ast.parse(s).body if isinstance(x,(ast.FunctionDef,ast.ClassDef)) and x.name==n]
 assert len(nodes)==1,n;return ast.get_source_segment(s,nodes[0])
def change(s,a,b,n=1):
 assert s.count(a)==n,(a,s.count(a),n);return s.replace(a,b)
def encode(v):return (json.dumps(v,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
def build(promotion):
 old=raw(E/'persistent-string-promotion-recovery-gate-source-v11/source_migration.py','acd8f18fc7a561196bc0b4eec6b6198732d0200230f62afc998695c94ff7417f').decode()
 recipe_ref=ref(C/'persistent-string-promotion-launch-candidate-v7.json','183ed42735688f875bb58e58bc84b6473ce6462b536bc7f2eed061658be8d1f2')
 recipe=doc(recipe_ref['path'],recipe_ref['sha256'])
 before=doc(recipe['pending_source_substitution']['path'],recipe['pending_source_substitution']['sha256'])
 assert len(recipe['actual_anchors'])==11 and all(v is None for v in recipe['actual_anchors'].values())
 static={
  'canonical_promotion':promotion,
  'v6_root_preservation_disposition':ref(C/'persistent-string-promotion-generation6-failure-preservation-root-disposition-v1.json','03328d58931aa11aad7a1477426df833215faf304b636b71bf4098808de8fa1c'),
  'v6_independent_preservation_review':ref(C/'persistent-string-promotion-generation6-preservation-independent-actual-review-v1.json','d7c29b653d67285e6e2a54a31b660f00629198b5d4b063b44f265eb0fdeb85d2'),
  'v6_whole_generation_manifest':ref(E/'persistent-string-promotion-failure-v6/archive-manifest.json','1647641bc519f4be7a0544749c975fff4cd7256b3ab09944b18cc924c9dcb5e2'),
  'v6_preservation_collection':ref(E/'persistent-string-promotion-generation6-preservation-actual-v1/tool-terminal-collection.json','5b45a79f193e9004ea888d973f28757480c5c4839f92c9636e9c4083f3fa22dd'),
  'v6_root_actual_review':ref(C/'persistent-string-promotion-generation6-preservation-root-actual-review-v1.json','563ecd8e55fd038c4b3a535178bfd225ee84935c0b84e14fc14518a9e7fed92c'),
  'v6_source_root_review':ref(C/'persistent-string-promotion-generation6-preservation-root-source-review-v1.json','2fdd390351b860e35b6fcb18d60b4d067cec0199f0689e95ac4ebf684d12c813'),
  'v6_source_peer_review':ref(C/'persistent-string-promotion-generation6-preservation-independent-source-review-v1.json','6a533671b624a4287781e84ec79969e2cca897282e38d5131a78b8bf7af30a8d'),
 }
 frozen=ref(C/'persistent-string-promotion-launcher-candidate-v11.json','5dc538339ccb3f91b84a94fb17ddae280ca55b84555ed380a1988944ac71176e')
 failed=doc(static['v6_root_preservation_disposition']['path'])['failed_collection']
 constants={
  'V12_STATUS':'SOURCE_CANDIDATE','V12_POOL_SOURCE':str(R/'rocq/AguaLArenaPoolCopy0.v'),
  'V12_POOL_BEFORE':before['retained_before_source']['path'],'V12_POOL_CANDIDATE':before['candidate_source']['path'],
  'V12_POOL_OLD':before['observed_canonical_sha256'],'V12_POOL_NEW':before['candidate_effective_sha256'],
  'V12_POOL_FAILED_SOURCE':'/workspace/.proof-native/linux-persistent-string-promotion-v6/AguaLArenaPoolCopy0.v',
  'V12_POOL_MANIFEST':static['v6_whole_generation_manifest']['path'],
  'V12_FROZEN_V11':frozen,'V12_V7_RECIPE':recipe_ref,'V12_INERT_V7_ANCHORS':recipe['actual_anchors'],
  'V12_STATIC_PROVENANCE':static,'V12_FAILED_COLLECTION':failed,
  'V12_CANDIDATE_SOURCE_REVIEW':ref(C/'pool-copy0-v6-qed-factor-independent-source-review-v1.json','72444137afe0918a8494a447b86617465fb61d616fc31ab9c644581241a2e006'),
  'V12_CANDIDATE_ROOT_ACTUAL':ref(C/'pool-copy0-v6-qed-factor-root-actual-review-v1.json','5054e57b7d5f890694327a2a89c922dbcf8df4189f5d3f6123c666e93a852b2c'),
  'V12_CANDIDATE_PEER_ACTUAL':ref(C/'pool-copy0-v6-qed-factor-independent-actual-review-v1.json','b4823568dc038677f0fb303ced9558955bcb86c1ce8b798e6684093f24d6a114'),
  'V12_V7_PLAN':recipe['plan'],'V12_V7_PINS':recipe['pins'],
  'V12_V7_SOURCE_PEER':ref(E/'persistent-string-promotion-launch-source-v7/independent-review/review.json','c446fff70e7b4be74cf45a1a40e5e9f4a2d713be06075801caefbe5c42ecaa41'),
  'V12_PROMOTION_FIELDS':None if promotion is None else sorted(doc(promotion['path'],promotion['sha256'])),
 }
 text='\n\n"""Additive V12: exact archived5167 view and physical current809b recipe."""\n'
 text+='\n'.join(k+' = '+repr(v) for k,v in constants.items())+'\n\n'
 core=part(old,'_v11_verify_current_recipe')
 core=core.replace('V11','V12').replace('v11_','v12_')
 core=change(core,'persistent_string_promotion_recovery_source_plan_v11','persistent_string_promotion_recovery_source_plan_v12')
 core=change(core,'loop_provenance, pool_provenance):','loop_provenance, pool_provenance, new_pool_provenance):')
 core=change(core,'V12_FROZEN_V10','V12_FROZEN_V11')
 core=core.replace('V12_V6_RECIPE','V12_V7_RECIPE').replace('V12_INERT_V6_ANCHORS','V12_INERT_V7_ANCHORS')
 core=change(core,"    prior,old_recipe=v10_verify_current_recipe(\n        V12PoolHistoricalSourceView(snapshot,'snapshot',pool_provenance),\n        old_recovery,historical,loop_provenance)","    prior,old_recipe=v11_verify_current_recipe(\n        V12PoolHistoricalSourceView(snapshot,'snapshot',new_pool_provenance),\n        old_recovery,historical,loop_provenance,pool_provenance)")
 core=core.replace('persistent_string_promotion_v6_','persistent_string_promotion_v7_')
 for a,b in [('linux-persistent-string-promotion-v6','linux-persistent-string-promotion-v7'),('persistent-string-promotion-v6.log','persistent-string-promotion-v7.log'),('persistent-string-promotion-actual-launch-v6','persistent-string-promotion-actual-launch-v7'),('persistent-string-promotion-boundary-bindings-v6','persistent-string-promotion-boundary-bindings-v7')]:core=change(core,a,b)
 core=change(core,'inert_pending_V5_whole_preservation_canonical_promotion_and_fresh_dispatch','inert_pending_V6_preservation_canonical_promotion_and_fresh_dispatch')
 core=change(core,"'failed_v4_generation_reusable_or_accepted','failed_v5_generation_reusable_or_accepted',","'failed_v4_generation_reusable_or_accepted','failed_v5_generation_reusable_or_accepted','failed_v6_generation_reusable_or_accepted',")
 core=change(core,"'failed_v4_artifacts_reusable','failed_v5_artifacts_reusable','proof_acceptance'","'failed_v4_artifacts_reusable','failed_v5_artifacts_reusable','failed_v6_artifacts_reusable','proof_acceptance'")
 core=change(core,"V12_POOL_BEFORE.replace('/before/','/after/')",'V12_POOL_CANDIDATE')
 core=change(core,'Private fictional-check core; the public entry is permanently HELD here.','Exact successor core; public entry first validates completed static provenance.')
 core=core.replace('exact V6','exact V7').replace('V12 V6 schema','V12 V7 schema').replace('unused V6 destinations','unused V7 destinations')
 core=change(core,'# Outer Pool view changes only old Pool reads. The unchanged V10 verifier\n    # constructs its own original Loop view for the original V4 predicate.','# Outer5167 view changes only historical V6 Pool reads. The unchanged\n    # V11 verifier retains its own31b and original Loop historical selectors.')
 text+=core+'\n\n'
 provenance=part(old,'_v11_pool_provenance').replace('V11','V12').replace('v11_','v12_').replace('73700','70628').replace('preservation_v5','preservation_v6').replace('failed V5','failed V6').replace('whole V5','whole V6')
 view=part(old,'V11PoolHistoricalSourceView').replace('V11','V12').replace('v11_','v12_')
 current=part(old,'v11_current_plan').replace('def v11_current_plan(','def v12_current_plan(').replace('persistent_string_promotion_v6_recovery_source_plan_v1','persistent_string_promotion_v7_recovery_source_plan_v1').replace('V11 fixed V6','V12 fixed V7').replace('V11 preserved','V12 preserved')
 text+=provenance+'\n\n'+view+'\n\n'+current+'\n\n'
 static_core=part(old,'v11_static_provenance').split("    promotion=values['canonical_promotion']",1)[0]
 static_core=static_core.replace('V11','V12').replace('v11_','v12_').replace("'v5_","'v6_").replace('generation5','generation6').replace('preservation_v5','preservation_v6').replace('73700','70628').replace('64642','20696').replace('4282c6','27611d').replace('6080e94cbed49f297ad236c1c3b8fe49aa0fcde57b237719e545982d04d9059c','4ff6cd1dfdd2616712baccdf905d72029bbcadb97155f1ec2265d909668feb19').replace('44407803','47944859').replace('13289','13343')
 static_core=change(static_core,"root['per_poll_local_recorded_utc_available']is False and root['per_poll_clock_chronology_claimed']is False","root['per_poll_local_recorded_utc_available']is True and root['per_poll_clock_chronology_claimed']is True")
 static_core=static_core.replace('untimed-poll scope','strict timed-poll scope').replace('V5','V6')
 static_core=change(static_core,"    for value in (source,source_peer):\n        for key in ('compiler_launch_authorized','proof_acceptance','full_port_complete'):\n            require(value[key]is False,'V12 archive source cannot grant compiler authority')", "    require(source['compiler_launch_authorized']is False and source_peer['execution_authorization']is False,\n            'V12 exact root/peer archive-source authority fields')\n    for value in (source,source_peer):\n        for key in ('proof_acceptance','full_port_complete'):\n            require(value[key]is False,'V12 archive source cannot grant proof authority')")
 text+=raw(H/'activation-and-public.py').decode()+'\n\n'+static_core+raw(H/'promotion-checks.py').decode()+'\n'
 result=old+text
 ot,nt=ast.parse(old),ast.parse(result)
 original={n.name:ast.get_source_segment(old,n) for n in ot.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
 after={n.name:ast.get_source_segment(result,n) for n in nt.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
 assert len(after)==sum(isinstance(n,(ast.FunctionDef,ast.ClassDef)) for n in nt.body),'duplicate definitions'
 assert result.startswith(old) and all(after[n]==s for n,s in original.items())
 return result,{'unchanged_v11_prefix_sha256':hashlib.sha256(old.encode()).hexdigest(),'unchanged_v11_definitions':sorted(original),'added_definitions':sorted(set(after)-set(original)),'static_provenance':static,'v7_inert_anchor_count':11,'current_physical_pool_sha256':constants['V12_POOL_NEW'],'historical_5167_source':before['retained_before_source'],'proof_acceptance':False,'full_port_complete':False}
if __name__=='__main__':
 assert len(sys.argv)==2 and re.fullmatch('[0-9a-f]{64}',sys.argv[1]),'exact real canonical promotion SHA required'
 promotion=ref(C/'pool-copy0-v6-qed-factor-canonical-source-promotion-v1.json',sys.argv[1])
 source,report=build(promotion);raw(Path(__file__));report['checked_source_metadata']=checked
 for path,data in [(H/'source_migration_v12.draft02.py',source.encode()),(H/'conservation-v2.json',encode(report))]:
  with path.open('xb')as f:f.write(data)
 print(json.dumps({'migration_sha256':hashlib.sha256(source.encode()).hexdigest(),'unchanged_definitions':len(report['unchanged_v11_definitions']),'added_definitions':report['added_definitions'],'full_port_complete':False},sort_keys=True))
