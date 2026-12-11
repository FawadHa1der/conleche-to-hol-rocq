"""Seal the finite source review; do not dereference runtime input maps."""
import hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-generation5-preservation-source-v1';P=Path(__file__).parent
pins={}
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def check(p,h=None):
 p=Path(p);v=sha(p)
 if h is not None:assert v==h,(str(p),v,h)
 assert str(p)not in pins or pins[str(p)]==v
 pins[str(p)]=v;return {'path':str(p),'sha256':v}
def read(p,h=None):check(p,h);return json.loads(Path(p).read_bytes())
def save(p,v):
 b=(json.dumps(v,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
 with p.open('xb')as f:f.write(b)
 return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest()}
author=read(H/'manifest.json','4ae66637cfb1e68784694d0a39bca7ea50eda0f9a78d107d4c8d00c9778b397e')
assert len(author['checked_files'])==38
for p,h in author['checked_files'].items():check(p,h)
author_freeze=check(H/'freeze.json','5fb789f044db77a968ffc32ba8b30c8f6e4bc1839a199977140711e8732fe9a2')
candidate=check(C/'persistent-string-promotion-generation5-preservation-source-candidate-v1.json','f87ef53c937356184ff2bf834ba27229dd14df3aa27d6473e74533943d52cc01')
check(E/'persistent-string-promotion-generation5-preservation-source-freeze-collection-v1.json')
child_specs=[('persistent-string-promotion-generation5-preservation-root-launcher-peer-v1','9bae4f78af356e14972f793e270d6cf1270e58fcb2edbbc8831240bebeb10e15','fd8fa2bf02e9d9065afe21d59d6d12c91c40fa125170638fc8a263ef7cd2432c','d139ca20ff1337c26c74e41d8cd967012f4771574338a560c47e2bf8189e8a24',27),('persistent-string-promotion-generation5-preservation-timeout-peer-v1','ee61b4e3329b6f7b462afd15590d656c5e2495ff04216f03b5fd3db7f4514952','5f32e9efed3d00f21420337cd5f029ce8544bb3650f9d4a121872e7f95ecc89a','ca1230c2c5344d8b5360391bdffba42d77996c9722b6e175b677cb62c5e78639',39)]
children=[]
for name,rh,mh,fh,count in child_specs:
 D=E/name;report=read(D/'review.json',rh);manifest=read(D/'manifest.json',mh);freeze=read(D/'freeze.json',fh)
 assert report['source_review_passed'] is True and report['blocking_findings']==[] and report['source_only_checks']==count
 for mapping in (report['checked_files'],manifest['checked_files']):
  for p,h in mapping.items():check(p,h)
 children.append({'review':{'path':str(D/'review.json'),'sha256':rh},'manifest':{'path':str(D/'manifest.json'),'sha256':mh},'freeze':{'path':str(D/'freeze.json'),'sha256':fh},'passed':count})
own=read(P/'source-check-results.json');assert own['passed']==45
for p,h in own['checked_files'].items():check(p,h)
for n in ('check-source.py','source-check-tool-collection.json','seal-review.py'):check(P/n)
tool=read(P/'source-check-tool-collection.json');assert tool['result']['exit_code']==0 and tool['result']['chunk_id']=='a1acc5'
author_results=read(H/'source-test-results.json');assert author_results['passed']==47 and author_results['worker_main_or_archive_helpers_called'] is False
report={
 'schema':'persistent_string_promotion_generation5_preservation_independent_source_review_v1',
 'source_review_passed':True,'blocking_findings':[],'reviewer':'hol_outer_peer',
 'scope':'Independent source and finite retained metadata-descriptor review. No worker/main, archive helper, live process/resource scan, binary/toolchain, compilation, or runtime payload input map was executed or dereferenced. The author47 checks were inspected; independent45 descriptor/AST checks plus27 launcher and39 fictional timeout checks passed.',
 'worker':check(H/'worker.py','19e8e4ae57b7e973a2f38f4409fcae19938413f793669d0a50cb1d0a79df736a'),
 'recipe':check(H/'launch-recipe.json','1b66732ff31c54b89db0771fa6dd4aea6ba9d9ea76633c77e2579aa5cc0769ee'),
 'root_launcher':check(E/'persistent-string-promotion-generation5-preservation-root-source-v1/launch.py','aca32de3871608c89ec2b37d5e4040ac984abd77962f9cf27d98d315de99aacf'),
 'root_launcher_command_template':check(E/'persistent-string-promotion-generation5-preservation-root-source-v1/command-template.json','543c9a437030a82c007e54e06e988daabde2d621a59e7d9ebd0507cf6a09e8c8'),
 'source_candidate':candidate,'source_freeze':author_freeze,'independent_checks':111,'independent_check_breakdown':{'descriptor_and_conservation':45,'launcher':27,'fictional_timeout':39},'author_checks_inspected':47,'author_checks_rerun':False,'child_reviews':children,
 'verified_contracts':[
  'All15 non-main functions are byte-identical to worker08c; exact archive creation/member readback/gzip CRC,size,EOF/tar-padding/reinventory logic is conserved.',
  'Failed SOURCE is canonical and staged PoolCopy0.v31b. Current canonical/staged Loop9b and retained-before Loop5bad are separate exact pins. Proposed future PoolCopy0 source is not used.',
  'Exact2480 worker pins reconstructed from authenticated descriptor maps cover951 receipt-declared inputs,115 receipt pins,574 raw-evidence pins,689 markers and all132 root-retained controls; worker and loader make2482 runner inputs. Payload digests remain declarations until root/runner actual hashing.',
  'Full20 actual return IDs/session73700 compose with unchanged full11 failed terminal validator; outer/producer exit1 is distinct from inner resource_stopped/-15, exact wall-cap/signal identity and empty log.',
  'Current failed proof history is exactly466 leader records and38 required controls derived from prior351/33 plus115 explicit receipt leaders and five observed attempt controls. Metadata capture creates no ordinary job and makes no current absence claim.',
  'Exact failedtree census12411 files/718 directories/99085223 bytes and689 markers577 reused+112 fresh are retained; byte preservation remains future actual work.',
  'New exclusive failure-v5, actual-v1 and jobs-v1 destinations, exact loader/runner input/output dispatch,600s2GiB7GiB shared-lock policy,9GiB headroom/2GiB disk and fresh466/38 admission remain mandatory.',
  'Root launcher has only12 literal changes fromba2918; seven helpers and SIGTERM, complete scanner, policy and runner dispatch logic are conserved.'
 ],
 'preserved_source_test_failures':['Author metadata-union attempt refused before production generation; corrected574 raw plus115 receipts closure preserves source failure.','Author fixture initially omitted production fixed return-vector predicate; failed test and correction retained, worker unchanged.'],
 'future_actual_requirements':['Root rehash of full declared2482 inputs under explicit scope.','Fresh complete466-group/38-control absence, resource/serial admission and exact source authority.','Complete actual start/all polls/terminal collection and supervised receipt/resource evidence.','Independent actual whole archive/readback/inventory review before source mutation or reuse.'],
 'future_recovery_note':'Real inner exit-15 remains raw. Future later_history successor must admit signed resource_stopped receipts with status/signal consistency; V10 nat(exit_code) is insufficient and is not modified or bypassed here.',
 'runtime_input_map_dereferenced':False,'actual_archive_created':False,'actual_preservation_accepted':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False,
 'checked_files':dict(sorted(pins.items()))}
rp=C/'persistent-string-promotion-generation5-preservation-independent-source-review-v1.json';rr=save(rp,report)
manifest=save(P/'manifest.json',{'schema':'persistent_string_promotion_generation5_preservation_peer_manifest_v1','review':rr,'checked_files':dict(sorted({**pins,str(rp):rr['sha256']}.items())),'proof_acceptance':False,'full_port_complete':False})
freeze=save(P/'freeze.json',{'schema':'persistent_string_promotion_generation5_preservation_peer_freeze_v1','review':rr,'manifest':manifest,'independent_checks':111,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'review':rr,'manifest':manifest,'freeze':freeze,'checked_files':len(pins),'independent_checks':111,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
