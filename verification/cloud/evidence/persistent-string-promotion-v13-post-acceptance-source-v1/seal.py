"""Freeze finite source/metadata only. No generated consumer or provider execution."""
import hashlib
import json
from pathlib import Path

R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-v13-post-acceptance-source-v1'
CONTRACT=E/'persistent-string-promotion-v13-post-acceptance-integration-contract-v1'
CURRENT=E/'persistent-string-promotion-v13-post-current-base-fragment-v1'
FIXTURES=E/'persistent-string-promotion-v13-core-metadata-consumer-fixtures-v1'
files={};sizes={}

def digest(raw):return hashlib.sha256(raw).hexdigest()
def encode(value):return (json.dumps(value,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
def read(path,sha=None):
    path=Path(path);assert path.is_relative_to(C)and path.suffix in ('.py','.json','.md','.txt','.diff')
    assert path.resolve(strict=True)==path and path.stat().st_size<=16*2**20
    raw=path.read_bytes();actual=digest(raw);assert sha is None or actual==sha,(str(path),sha,actual)
    assert str(path)not in files or files[str(path)]==actual
    files[str(path)]=actual;sizes[str(path)]=len(raw);return raw
def doc(path,sha=None):return json.loads(read(path,sha))
def ref(path):return {'path':str(path),'sha256':files[str(path)]}
def write(path,value):
    raw=encode(value)
    with path.open('xb')as stream:stream.write(raw)
    return {'path':str(path),'sha256':digest(raw)}

own=['build.py','metadata_summary.py','fictional_source_fixtures.py','test_build.py','test-build-tool-return.json','CONTRACT.md','attempt01/test_build.py','attempt01/build.py','attempt01/test-tool-return.json','fictional-conservation-results.json','PARAMETERS.pending.json','AUTHOR_STATUS.json','seal.py']
for name in own:read(H/name)
assert files[str(H/'build.py')]=='2399b15ddcddd9afe74caa395455e385e4dab62f2d9d9b6612b39218eb86ebd1'
assert files[str(H/'metadata_summary.py')]=='784a426b80e929e9554fbf0cc4827f6732cc8326332ad5e47675132a45fa6b9d'
contract=doc(CONTRACT/'manifest.json','4aa7b049865ebb99edbdf0b6c68d02e7ebe3fbc163f7e55ece682d5240d4148e')
for name in ('contract.json','PARAMETERS.pending.json','freeze.json'):read(CONTRACT/name)
assert files[str(CONTRACT/'contract.json')]=='f1e9da297d7079389853a0c962e5ce62bb4cbb14265e71598d7a7f0fa068eff3'
for path,row in contract['source_inputs'].items():
    assert row['path']==path;raw=read(path,row['sha256']);assert len(raw)==row['bytes']
packets=[(CURRENT,'9036979b8376bac47fe006a4f28e826979dc42bebc347265499278d3744e9ae5','59d1795349e07cc379dadce069641613703c94d3832bbae7f415cca1885b755e','3ed4cf819cd2cd4fe15a2f72661bb58574bd375438e35b42b57dbb3492970ea7'),(FIXTURES,'67e7d08ae13832d6741c8d3859ee4604ef2b1954c73c91872ceb48e639ee279e','b03701d210f41db2f86c0f6e946814368536196896184dd5b82ee838d814e387','2b55872b995941bb545ad9e58e92851b056b46501cd5c5e5360792ce8fb8bfbd')]
allowlist={str((H/name).relative_to(R))for name in own+['manifest.json','freeze.json','freeze-tool-return.json','commit-allowlist.txt']}
allowlist.update(str((CONTRACT/name).relative_to(R))for name in ('contract.json','PARAMETERS.pending.json','manifest.json','freeze.json'))
for directory,manifest_sha,freeze_sha,allowlist_sha in packets:
    manifest=doc(directory/'manifest.json',manifest_sha);doc(directory/'freeze.json',freeze_sha)
    for path,sha in manifest['files'].items():read(path,sha)
    names=read(directory/'commit-allowlist.txt',allowlist_sha).decode().splitlines()
    for name in names:
        path=R/name;assert path.is_relative_to(directory);read(path);allowlist.add(str(path.relative_to(R)))
with(H/'commit-allowlist.txt').open('x')as stream:stream.write('\n'.join(sorted(allowlist))+'\n')
read(H/'commit-allowlist.txt')
test=doc(H/'test-build-tool-return.json');assert test['result']['chunk_id']=='3e0352'and test['result']['exit_code']==0
fixture_report=doc(FIXTURES/'report.json','ab04e62c2a101d0823cb331478efcfbcf1ae94cca1aec5b57bfe458c533e9250')
manifest={'schema':'promotion_v13_core_metadata_consumer_author_manifest_v1','author_task':'/root/hol_next_execution_review','source_builder':ref(H/'build.py'),'metadata_fragment':ref(H/'metadata_summary.py'),'current_base_fragment':ref(CURRENT/'current_base.py'),'contract':ref(CONTRACT/'contract.json'),'fictional_conservation':ref(H/'fictional-conservation-results.json'),'pending_parameters':ref(H/'PARAMETERS.pending.json'),'author_status':ref(H/'AUTHOR_STATUS.json'),'builder_test_return':ref(H/'test-build-tool-return.json'),'metadata_fixture_report':ref(FIXTURES/'report.json'),'metadata_fixture_freeze':ref(FIXTURES/'freeze.json'),'current_base_freeze':ref(CURRENT/'freeze.json'),'files':dict(sorted(files.items())),'file_bytes':dict(sorted(sizes.items())),'file_count':len(files),'source_metadata_bytes':sum(sizes.values()),'author_checks':{'builder':15,'metadata_helpers':37,'current_base':18},'checks_are_author_not_independent':True,'commit_allowlist':ref(H/'commit-allowlist.txt'),'commit_allowlist_paths':len(allowlist),'actual_candidate_sources_generated':False,'source_review_passed':False,'integrated_source_clearance':False,'actual_acceptance_created':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
manifest_ref=write(H/'manifest.json',manifest)
freeze={'schema':'promotion_v13_core_metadata_consumer_author_freeze_v1','manifest':manifest_ref,'source_builder':manifest['source_builder'],'metadata_fragment':manifest['metadata_fragment'],'current_base_fragment':manifest['current_base_fragment'],'file_count':len(files),'source_metadata_bytes':sum(sizes.values()),'author_checks':manifest['author_checks'],'checks_are_author_not_independent':True,'source_review_passed':False,'independent_review_pending':True,'actual_candidate_sources_generated':False,'actual_acceptance_created':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
freeze_ref=write(H/'freeze.json',freeze)
print(json.dumps({'manifest':manifest_ref,'freeze':freeze_ref,'builder':manifest['source_builder'],'metadata_fragment':manifest['metadata_fragment'],'current_base_fragment':manifest['current_base_fragment'],'file_count':len(files),'source_metadata_bytes':sum(sizes.values()),'commit_allowlist':manifest['commit_allowlist'],'commit_allowlist_paths':len(allowlist),'actual_candidate_sources_generated':False,'full_port_complete':False},sort_keys=True))
