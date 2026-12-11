"""Freeze completed V4 source candidate and finite metadata; never run its procedure."""
import hashlib,json
from pathlib import Path
H=Path(__file__).resolve().parent;E=H.parent;C=E.parent
def raw(path):
    path=Path(path);assert path.is_file()and not path.is_symlink()and path.stat().st_size<=64*2**20;return path.read_bytes()
def sha(value):return hashlib.sha256(value).hexdigest()
def encode(value):return(json.dumps(value,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
def save(path,value):
    b=encode(value);path.open('xb').write(b);return{'path':str(path),'sha256':sha(b)}
generation=json.loads(raw(H/'source-generation.json'));checks=json.loads(raw(H/'candidate-test-results.json'));fixtures=json.loads(raw(H/'generator-test-results.json'));conservation=json.loads(raw(H/'conservation.json'))
assert fixtures['checks_passed']==104 and checks['source']==generation['source']and checks['checks_passed']>70
assert len(conservation['unchanged_definitions'])==22 and len(conservation['changed_assignments'])==8 and conservation['all22_definitions_byte_identical']is True
owned=['INTERFACES.md','build-source.py','test-generator.py','generator-test-results.json','generator-test-tool-return.json','parameters.template.json','parameters.capture-collector-reviews-pending.json','parameters.collector-review-pending.json','parameters.resolved.json','test-candidate.py','candidate-test-results.json','candidate-test-tool-return.json','freeze-source.py','source-generation.json','generation-tool-return.json',*{Path(p).name for p in generation['files']}]
paths={H/name for name in owned}|{Path(p)for p in checks['checked_files']}
files={};sizes={}
for p in sorted(paths):b=raw(p);files[str(p)]=sha(b);sizes[str(p)]=len(b)
for p,d in checks['checked_files'].items():assert files[p]==d
for p,d in generation['files'].items():assert files[p]==d
closure=json.loads(raw(H/'writer-closure-requirements.json'))
flags={'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
manifest=save(H/'manifest.json',{'schema':'persistent_string_promotion_boundary_driver_v4_source_manifest_v1','checked_files':files,'file_sizes':sizes,'file_count':len(files),'total_bytes':sum(sizes.values()),'owned_files':[str(H/name)for name in sorted(set(owned))],'required_writer_root_context_bound_without_dereference':closure['required_writer_root_checked_files'],'root_writer_context_map_dereferenced':False,**flags})
freeze=save(H/'freeze.json',{'schema':'persistent_string_promotion_boundary_driver_v4_source_freeze_v1','manifest':manifest,'source':generation['source'],'generator_fixture_checks':104,'candidate_source_checks':checks['checks_passed'],'all22_definitions_byte_identical':True,'actual_boundary_review_passed':False,'independent_root_source_review_pending':True,**flags})
print(json.dumps({'manifest':manifest,'freeze':freeze,'source':generation['source'],'file_count':len(files),'candidate_checks':checks['checks_passed'],**flags},sort_keys=True))
