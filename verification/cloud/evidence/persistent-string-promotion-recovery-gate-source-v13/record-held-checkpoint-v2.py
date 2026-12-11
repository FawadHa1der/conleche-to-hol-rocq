"""Record a held source checkpoint; does not generate or admit operational sources."""
import pathlib,hashlib,json
R=pathlib.Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';H=C/'evidence/persistent-string-promotion-recovery-gate-source-v13'
refs={
'migration_source':(H/'migration/draft02/source_migration_v13.draft.py','b62997ab33ec7ed605cad3a560cb333ec1b6e4e6e6c0c6688e4acdcbfd46f3ed'),
'migration_manifest':(H/'migration/source-manifest.json','eaf97dc55375a3f9cd2c4f970dc5b8997c245852dc699fdb5765281cda921c8d'),
'migration_freeze':(H/'migration/source-freeze.json','52bf7830f436eb9ed85f035e62fd5c8f6866890ca6af7926f8f840e3db9ccf4b'),
'migration_independent':(H/'migration-independent-draft02-v1/review.json','7eaf51b730833a45b38db078aaf2e5159097d141131e07a230be2c1ef441f49f'),
'migration_independent_manifest':(H/'migration-independent-draft02-v1/manifest.json','064308a838b75c3514e195402a490e9508b05d695861891a7743fa299bed7368'),
'migration_independent_freeze':(H/'migration-independent-draft02-v1/freeze.json','dd3fc712e259b9c1976c229354f9648d4440ac3e1c0e2fb0b0ad9d2298d41968'),
'helper_source':(H/'routes/recovery_operational_v13.draft03.py','101d3facab7193a1fa7af0dd04b32071ffef27af36b83ad5dd56221698ea16b6'),
'helper_manifest':(H/'routes/source-manifest.json','47fc092e13af8b83035bd03089c2f45896e5e2271a15aa806df53ccfd105544c'),
'helper_freeze':(H/'routes/source-freeze.json','0cbb1f4da058137a60a483b8f0c1102fe79d1ba91220428c2866fcee0b797ff1'),
'helper_independent':(H/'routes-independent-draft03-v1/review.json','660123da2d90d848424384a2a05ed63c7ce0e9fc5db395d5d65b881573cbc62b'),
'helper_independent_manifest':(H/'routes-independent-draft03-v1/manifest.json','0158f628ac5250e25c86e7d75d281f9538a6f5b1b46ca12cef7c37688dfa05ba'),
'helper_independent_freeze':(H/'routes-independent-draft03-v1/freeze.json','ba814e0d077a9923221474c6c7e7a89bc7c80ad9880257914388a1053fbb9dee'),
'capacity_hold':(H/'integration/capacity-hold.json','655c2f8feff720f68b13766399d8f937ca18ab8d66b9ff0df8736efb8c5d9c3a'),
'prepared_unexecuted_generator':(H/'integration/build-combined-source.py','4b7483616920706b899e0970908f0aafcbd7fab39cc92238a1100c0a3a864254'),
'census':(H/'routes/count-census-v1/census.json','381f29f89ecc47bcdea55133518503590e88419269b0466b4ec32d9e8e45df28'),
'census_manifest':(H/'routes/count-census-v1/manifest.json','458bd44024a25835950880fb72a9ec1847d3b27eaaaa46ff64218a589f125b46'),
'census_freeze':(H/'routes/count-census-v1/freeze.json','25bfcee97d4237e5c4e89e11d3ad9350d5cad8eeab614d6274dfe71a3db4b6ce')}
checked={}
for name,(p,h)in list(refs.items()):
 b=p.read_bytes();assert len(b)<=16*2**20 and hashlib.sha256(b).hexdigest()==h,(name,str(p));refs[name]={'path':str(p),'sha256':h};checked[str(p)]=h
for name,passed,findings in [('migration_independent','component_source_review_passed','blocking_findings'),('helper_independent','component_source_correspondence_passed','source_blocking_findings')]:
 d=json.loads(pathlib.Path(refs[name]['path']).read_bytes());assert d[passed]is True and d[findings]==[]
record={'schema':'persistent_string_promotion_v13_held_source_checkpoint_v1','issuer':'source_author','components':refs,'checked_source_metadata':checked,'reviewed_source_correspondence_only':True,'new_helper_routes_source_reviewed':True,'completed_static_migration_source_reviewed':True,'combined_guard_outer_launcher_generated':False,'existing_inputs_class_sha256':'33c911be02b81f3fddd44e2e378bdeb5d30ad7778895519ce99a401b48804f23','caps_unchanged':True,'count_limit':16384,'per_leaf_bytes':256*2**20,'aggregate_bytes':2*2**30,'source_review_passed':False,'blocking_findings':['Measured present required physical closure exceeds16384; including frozen route evidence also exceeds2GiB. Future controls remain unbudgeted.'],'proposed_archive_digest_design_not_implemented':True,'runtime_feasible':False,'actual_capture_performed':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
p=C/'persistent-string-promotion-recovery-held-source-checkpoint-v13.json';b=(json.dumps(record,indent=2,sort_keys=True)+'\n').encode()
with p.open('xb')as f:f.write(b)
print(json.dumps({'held_checkpoint':{'path':str(p),'sha256':hashlib.sha256(b).hexdigest()},'direct_source_metadata_pins':len(checked),'runtime_feasible':False},sort_keys=True))
