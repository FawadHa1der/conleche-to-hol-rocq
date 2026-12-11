"""Seal completed retry driver source and applicability context only; no runtime call."""
import hashlib,json
from pathlib import Path
H=Path(__file__).resolve().parent;TARGET=H.parent
def raw(path):
    path=Path(path);assert path.is_file()and not path.is_symlink()and path.stat().st_size<=64*2**20;return path.read_bytes()
def sha(value):return hashlib.sha256(value).hexdigest()
def encode(value):return(json.dumps(value,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
def save(path,value):
    b=encode(value);path.open('xb').write(b);return{'path':str(path),'sha256':sha(b)}
generation=json.loads(raw(TARGET/'source-generation.json'));checks=json.loads(raw(H/'candidate-test-results.json'))
fixtures=json.loads(raw(H/'generator-tests-results.json'));handoff=json.loads(raw(H/'main-handoff-tests-results.json'));conservation=json.loads(raw(TARGET/'conservation.json'))
assert fixtures['checks_passed']==104 and handoff['checks_passed']==31 and checks['checks_passed']>70
assert checks['source']==generation['source']and len(conservation['unchanged_definitions'])==22 and len(conservation['changed_assignments'])==8 and conservation['all22_definitions_byte_identical']is True
assert generation['generator']['path']==str(H/'build-source.py')and generation['generator']['sha256']=='c723c748ca640f2f366077ea3c9452952bcba794d1d608488635500f3d9e3a18'
owned=['INTERFACES.md','build-source.py','build-source.shadow-corrected.py','generator-delta.json','test-generator.py','test-main-handoff.py','generator-tests-results.json','generator-tests-tool-return.json','main-handoff-tests-results.json','main-handoff-tests-tool-return.json','fixture-setup-tool-return.json','parameters.template.json','parameters.resolved.json','test-candidate.py','candidate-checker-delta.json','candidate-test-results.json','candidate-test-tool-return.json','selected-source-applicability.json','generation-tool-return.json','freeze-source.py']
paths={H/name for name in owned}|{Path(p)for p in checks['checked_files']}|{Path(p)for p in generation['files']}|{TARGET/'source-generation.json',TARGET/'build-source.py',TARGET/'attempt01-generation-tool-return.json'}
files={};sizes={}
for p in sorted(paths):b=raw(p);files[str(p)]=sha(b);sizes[str(p)]=len(b)
for p,d in checks['checked_files'].items():assert files[p]==d
for p,d in generation['files'].items():assert files[p]==d
assert files[str(TARGET/'build-source.py')]=='bf80692f07b2c7d1eadf61351fb1cf2ec10cb6b23de3f8e7059e98f10de9ba0f'
closure=json.loads(raw(TARGET/'writer-closure-requirements.json'));applicability=json.loads(raw(H/'selected-source-applicability.json'))
flags={'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
manifest=save(TARGET/'manifest.json',{'schema':'persistent_string_promotion_boundary_driver_v4_source_manifest_v1','checked_files':files,'file_sizes':sizes,'file_count':len(files),'total_bytes':sum(sizes.values()),'owned_retry_files':[str(H/name)for name in sorted(owned)],'required_writer_root_context_bound_without_dereference':closure['required_writer_root_checked_files'],'root_writer_context_map_dereferenced':False,'selected_acceptance_source_applicability':applicability,'historical_failed_generator_preserved':True,**flags})
freeze=save(TARGET/'freeze.json',{'schema':'persistent_string_promotion_boundary_driver_v4_source_freeze_v1','manifest':manifest,'source':generation['source'],'generator_fixture_checks':104,'main_parameter_handoff_checks':31,'candidate_source_checks':checks['checks_passed'],'all22_definitions_byte_identical':True,'selected_acceptance_contract':applicability['selected_acceptance_contract'],'applicability_root_review':applicability['root_review'],'actual_boundary_review_passed':False,'independent_root_source_review_pending':True,**flags})
print(json.dumps({'manifest':manifest,'freeze':freeze,'source':generation['source'],'file_count':len(files),'candidate_checks':checks['checks_passed'],**flags},sort_keys=True))
