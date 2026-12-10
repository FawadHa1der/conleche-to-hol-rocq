import ast,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-boundary-builder-source-v3';OLD=E/'persistent-string-promotion-boundary-builder-source-v2'
P=E/'persistent-string-promotion-boundary-builder-independent-source-v3';PRIOR=E/'persistent-string-promotion-boundary-builder-independent-source-v2'
OUT=C/'persistent-string-promotion-boundary-builder-independent-source-review-v3.json'
SKIP=E/'persistent-string-promotion-boundary-selection-v2/attempt01/alias-counterexample-v1.json'
pins={}
def bind(p,h=None):
 assert p!=SKIP,'actual metadata witness must not be opened by source reviewer'
 raw=p.read_bytes();actual=hashlib.sha256(raw).hexdigest()
 if h is not None:assert actual==h,str(p)
 assert str(p)not in pins or pins[str(p)]==actual
 pins[str(p)]=actual;return raw
def ref(p):
 assert p!=SKIP
 return {'path':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest()}
def save(p,v):
 with p.open('x')as f:f.write(json.dumps(v,indent=2,sort_keys=True)+'\n')
bind(H/'materialize_boundary.py','723bfaff98e69a26868b438e960b925df6a47ed51a9cb2a2d91befb5a963ab4f')
author=json.loads(bind(H/'manifest.json','ed04509beb20fe15909f68d13e3b07327038a0460e9291edde18c12ccb745fa0'))
bind(H/'freeze.json','470da01685d57be6330fba066acbad2455d871ab96fd34e416f946b43dfe4540')
bind(C/'persistent-string-promotion-boundary-builder-source-candidate-v3.json','34a94305c3121e42b845a81b886d588a51ed55bc276a097b7623d06bda52d92d')
bind(E/'persistent-string-promotion-boundary-builder-source-freeze-collection-v3.json','099887cf031a98429b7e477836a6c875a6871c8e3254a4d907620da47d2559dd')
assert len(author['checked_files'])==29 and str(SKIP)in author['checked_files']
for p,h in author['checked_files'].items():
 if p!=str(SKIP):bind(Path(p),h)
prior=json.loads(bind(PRIOR/'manifest.json','9154c0b1539ae0a50fbe45e67edc3d687a12b22aa0bbaf6761e7a6731d28c5e6'))
for p,h in prior['checked_files'].items():bind(Path(p),h)
bind(PRIOR/'freeze.json','0be0c5737f5e5b227f54d81bb31776cf3d95f54a69834afe23ff109670a45a7b')
bind(E/'persistent-string-promotion-boundary-builder-independent-source-freeze-collection-v2.json','af68c76707b8ab7f819da480b18a5c4bc440949bc8152d0784e93c038d3f5021')
for p in sorted(P.iterdir()):
 if p.is_file():bind(p)
a=ast.parse((OLD/'materialize_boundary.py').read_bytes());b=ast.parse((H/'materialize_boundary.py').read_bytes())
norm=lambda t:[ast.dump(n,include_attributes=False)for n in t.body if not(isinstance(n,ast.ClassDef)and n.name=='RetainedSnapshot')]
assert norm(a)==norm(b)
defs=lambda t:{n.name:ast.dump(n,include_attributes=False)for n in t.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
da,db=defs(a),defs(b);assert set(da)==set(db)and sum(da[n]==db[n]for n in da)==29
assert (P/'author-reproduction-results.json').read_bytes()==(H/'alias-regression-results.json').read_bytes()
independent=json.loads((P/'independent-attempt01.stdout').read_bytes());assert independent['all_passed']is True and independent['check_count']==22
external={'path':str(SKIP),'sha256':author['checked_files'][str(SKIP)]}
review={'schema':'persistent_string_promotion_boundary_builder_independent_source_review_v3','reviewer':'v8_materializer_peer',
 'source':ref(H/'materialize_boundary.py'),'source_manifest':ref(H/'manifest.json'),'source_freeze':ref(H/'freeze.json'),
 'source_review_passed':True,'blocking_findings':[],'checked_files':dict(sorted(pins.items())),
 'prior_independent_review':ref(C/'persistent-string-promotion-boundary-builder-independent-source-review-v2.json'),
 'author_regressions_reproduced':164,'independent_checks_passed':22,'all_other29_definitions_and_module_AST_unchanged':True,
 'only_modified_definition':'RetainedSnapshot','only_alias':'/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3',
 'canonical_buffer_path':'/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12',
 'canonical_buffer_sha256':'fa67443527ed9647f760d807e2a38f26340757123e643c4639cf273ed15d5ea7',
 'Memory_descriptor_and_V8_Inputs_domains_unchanged':True,'root_and_command_input_maps_unchanged':True,
 'exact_V6_loop_and_following_receipt_policy_comparison_preserved':True,'physical_alias_identity_claimed':False,
 'author_source_control_entries_rehashed':28,'external_root_metadata_witness_not_opened':external,
 'external_metadata_witness_verified_here':False,'author_metadata_reference_map_dereferenced':False,
 'independent_checks':ref(P/'independent-attempt01.stdout'),'author_reproduction':ref(P/'author-reproduction-results.json'),
 'review_narrative':ref(P/'REVIEW.md'),'all_prior_source_and_failures_preserved':True,'independent_failed_test_attempts':0,
 'fixture_only_digest_rebinding_explicit':True,'production_predicate_spies_used':False,
 'actual_binary_alias_or_runtime_metadata_read':False,'actual_boundary_validated':False,'actual_prepare_or_gate_executed':False,
 'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
save(OUT,review);bind(OUT)
save(P/'manifest.json',{'schema':'persistent_string_promotion_boundary_builder_independent_source_manifest_v3',
 'checked_files':dict(sorted(pins.items())),'file_count':len(pins),'external_root_metadata_witness_not_opened':external,
 'source_review_passed':True,'source_only':True,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
save(P/'freeze.json',{'schema':'persistent_string_promotion_boundary_builder_independent_source_freeze_v3','review':ref(OUT),
 'manifest':ref(P/'manifest.json'),'source_review_passed':True,'actual_boundary_validated':False,
 'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
for p,h in pins.items():assert hashlib.sha256(Path(p).read_bytes()).hexdigest()==h
print(json.dumps({'review':ref(OUT),'manifest':ref(P/'manifest.json'),'freeze':ref(P/'freeze.json'),'file_count':len(pins)},sort_keys=True))
