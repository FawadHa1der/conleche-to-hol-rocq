"""Finite checkpoint of actual retry metadata and held capture-source generation."""
import datetime,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
D=E/'persistent-string-promotion-boundary-selection-v11-draft'
A=E/'persistent-string-promotion-v13-next-selection-source-v1'
HERE=Path(__file__).resolve().parent
EXTERNAL='/workspace/.proof-native/hol-remaining100-success-portable-jobs-v1/20261210T193131-f8900a0be951401b86b5876538ddcc53/receipt.json'
pins={};sizes={};own=set()
def read(p,h=None):
    p=Path(p);assert p.is_relative_to(R)or str(p)==EXTERNAL
    assert p.is_file() and not p.is_symlink() and p.stat().st_size<=16*2**20
    b=p.read_bytes();sha=hashlib.sha256(b).hexdigest();assert h is None or sha==h
    if str(p)==EXTERNAL:assert sha=='44dd063a918cc1e5935c83691cf2aff100ac5c40d34c3f5d51041d56856aafb9'
    assert str(p)not in pins or pins[str(p)]==sha
    pins[str(p)]=sha;sizes[str(p)]=len(b);return b
def add(p):
    p=Path(p);assert p.is_relative_to(R);read(p);own.add(p)
def doc(p,h=None):return json.loads(read(p,h))
def add_names(folder,names):
    for n in names:add(folder/n)
def save(p,x):
    b=(json.dumps(x,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
    with p.open('xb')as f:f.write(b)
    return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest()}
manifests=[
 (A/'driver-source-manifest.json','ef279088e0558dd3166c39bf6e7cebd65c67dabf6001c075a901c8d3b6c00b8d'),
 (A/'staged-source-manifest.json','8f0739276eedf14b43d9142c1984a7461f570728251c2440ade6ff9044048b15'),
 (A/'binder-stage-held-v1/manifest.json','9f96ec2923d3d22529e8c5bf104d4da4d1820beb6682d04ae4077fa6b424a802'),
 (A/'capture-packet-held-v1/manifest.json','b94eda361b4239f8bb6875a7251b32ce9f2d772723c7977117c3379ccb27d2fb'),
 (A/'resolved-validator-independent-v1/source-manifest.json','e218c4b8ef33272c02a5ec394748b4e1b3e0c19953435ac3a79ca870e88d2d9b'),
 (A/'actual-resolved-metadata-independent-v1/source-manifest.json','15d79d0b45c46b4cec0bdea9ec4acbde971f39259f8c9719cc2c403d9c6ff3d1'),
 (A/'actual-binding-metadata-independent-v1/source-manifest.json','6abb304cee56b7d03730099f8f924412076cef93d2736e160320948b1d7a704a'),
 (E/'persistent-string-promotion-v13-next-selection-driver-independent-v1/manifest.json','95ccebd57f3ea268f6e3cb9da9245d25e61589276bdcc48f9269825a8ea4d576'),
 (E/'persistent-string-promotion-v13-next-selection-staged-independent-v1/binder-capture-peer-v1/manifest.json','d6039b82401e69474d6aecc1706ef96fef3dccafb338707bb6366b5970e573f5'),
 (D/'selection-resolution-independent-v1/manifest.json','339a12fb27250e13274c8ec11513a7c9a20692d277de63857fd391e145b907d5'),
 (D/'binding-independent-v1/manifest.json','1f6ae7391cc9614223e71e298065f181a1481824f0fbf6af186f57d2fcc75a3d'),
 (D/'capture-packet-independent-v1/manifest.json','e097baed3e442f2aea12c684f8a7111da49a9e92a2f328cd3e644821550bbb95'),
 (E/'persistent-string-promotion-v13-advisory-identity-width-source-v2/manifest.json','c87f43275183e5c44b44f36e9970cc884764029b338ac83642fe7be4d87ba4cc'),
 (E/'persistent-string-promotion-v13-initial-capture-retry-phase-source-v1/manifest-v1.json','ff65744c5797ccf7380f7783980d4820f1aa2ad75e0cc3f5233e1c205a15d901'),
 (E/'persistent-string-promotion-v13-initial-capture-retry-phase-source-v1/supplement-v1/manifest.json','7beaf89cc37b9c2ad2b3ace51da0cfb9ee425d8b27e7c02898e46ef244a705aa'),
]
for path,h in manifests:
    m=doc(path,h);own.add(path)
    for p,j in m.get('checked_files',{}).items():read(p,j)
    for p,d in m.get('analysis_files',{}).items():
        assert len(read(p,d['sha256']))==d['bytes'];add(Path(p))
    for d in m.get('artifacts',{}).values():
        assert len(read(d['path'],d['sha256']))==d['bytes'];add(Path(d['path']))
    for n in m.get('own_packet_allowlist',[]):
        q=Path(n);add(q if q.is_absolute()else(R/q if n.startswith('verification/')else path.parent/q))
    for name in ('commit-allowlist.txt',):
        q=path.parent/name
        if q.exists():
            add(q)
            for n in q.read_text().splitlines():
                if n:
                    a=Path(n);add(a if a.is_absolute()else R/a)
    if path.name in ('manifest.json','source-manifest.json'):
        add_names(path.parent,['freeze.json','seal-tool-return.json'])
add_names(A,['driver-source-freeze.json','driver-seal-tool-return.json','staged-source-freeze.json','staged-seal-tool-return.json',
    'TEST_LABEL_CLARIFICATION.md','prepare_actual_binder_stage.py','prepare_actual_capture_packet.py','build.template.py'])
phase=E/'persistent-string-promotion-v13-initial-capture-retry-phase-source-v1'
allow=phase/'commit-allowlist-v1.txt';add(allow)
for n in allow.read_text().splitlines():
    if n:
        p=Path(n);add(p if p.is_absolute()else R/p)
root_sets={
 'persistent-string-promotion-v13-next-selection-root-driver-v1':['place.py','offline-review.json','source-generation.json','tool-return.json','parameters.json','review-concrete.py','concrete-offline-review.json','concrete-review-tool-return.json','review-observation.py','observation-review-tool-return.json'],
 'persistent-string-promotion-v13-next-selection-root-binder-v1':['place.py','offline-review.json','parameters.json','source-generation.json','tool-return.json','review-and-generate.py','concrete-offline-review.json'],
 'persistent-string-promotion-v13-next-selection-root-capture-builder-v1':['place.py','parameters.json','source-generation.json','tool-return.json','review-and-generate.py','concrete-offline-review.json'],
 'persistent-string-promotion-v13-advisory-identity-width-root-v2':['review-source.py','source-review-tool-return.json'],
 'persistent-string-promotion-v13-advisory-identity-width-observation-v2':['identity-widths.json','serializer-lengths.json','provenance.json','tool-return.json'],
}
for folder,names in root_sets.items():add_names(E/folder,names)
add_names(D/'source-resolution-observation-v1',['configuration.resolved.json','declaration.json','stat-census.json','provenance.json','tool-return.json'])
for n in ['binding-generation-v1','capture-packet-generation-v1']:add_names(D/n,['parameters.json','source-generation.json','tool-return.json'])
add_names(D,['selection-resolution-source-v1/resolve.draft04.py','binding-source-v1/build.draft03.py','capture-packet-source-v1/build.draft02.py','boundary-bindings.draft.json','history-selection.json'])
for name in ['persistent-string-promotion-v13-retry-driver-transform-root-source-review-v1.json',
 'persistent-string-promotion-v13-selection-resolution-root-source-review-v2.json',
 'persistent-string-promotion-v13-initial-selection-root-source-observation-v2.json',
 'persistent-string-promotion-v13-retry-binder-capture-transform-root-source-review-v1.json',
 'persistent-string-promotion-v13-binding-builder-root-source-review-v2.json',
 'persistent-string-promotion-v13-capture-packet-root-source-review-v2.json',
 'persistent-string-promotion-v13-advisory-identity-width-root-source-review-v2.json']:add(C/name)
g=doc(D/'capture-packet-generation-v1/source-generation.json','5ec9fb0c1776e25c201eaa4f0ae91d3080469e67061a6b5ca1a9d20d98cce5e4')
for p,d in g['actual_placed_files'].items():read(p,d['sha256']);add(Path(p))
obs=doc(C/'persistent-string-promotion-v13-initial-selection-root-source-observation-v2.json','cd947d91156cddb0285a224c1f3aad158cce0080615550627464a5abd1b606ed')
assert obs['source_observation_checked']is True and obs['input_count']==15721 and obs['physical_bytes_stat_only']==1879160269
assert obs['old15714_pins_preserved']is True and obs['mandatory_freeze_selected']is True
assert g['actual_six_source_files_placed']is True and g['actual_prepare_or_capture_executed']is False
add(Path(__file__))
inventory=save(HERE/'inventory.json',{'schema':'promotion_v13_retry_capture_source_checkpoint_inventory_v1',
    'checked_files':dict(sorted(pins.items())),'file_sizes':dict(sorted(sizes.items())),
    'file_count':len(pins),'bytes':sum(sizes.values()),'source_metadata_only':True,
    'proof_acceptance':False,'full_port_complete':False})
checkpoint=save(C/'persistent-string-promotion-v13-retry-capture-source-root-checkpoint-v1.json',{
    'schema':'promotion_v13_retry_capture_source_root_checkpoint_v1','issuer':'root',
    'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'inventory':inventory,
    'source_observation':{'path':str(C/'persistent-string-promotion-v13-initial-selection-root-source-observation-v2.json'),'sha256':'cd947d91156cddb0285a224c1f3aad158cce0080615550627464a5abd1b606ed'},
    'capture_source_generation':{'path':str(D/'capture-packet-generation-v1/source-generation.json'),'sha256':'5ec9fb0c1776e25c201eaa4f0ae91d3080469e67061a6b5ca1a9d20d98cce5e4'},
    'input_count':15721,'physical_bytes_stat_only':1879160269,'all_old15714_pins_retained':True,
    'binding_sha256':'77419c40ae666bcf0864a5d138fe36d1bae08aa4ea6b9ba9f1bb8b0e89796011',
    'binding_metadata_independent_checks':129,'six_source_files_placed':True,'six_source_file_bytes':47757,
    'advisory_width_stat_completed':True,'five_capture_metadata_conditional_bytes':54458086,
    'ordinary_proof_audit_archive_jobs':13,'rocq_promotion_markers':692,'rocq_promotion_target':694,
    'scope':'Source/stat, binding/companion and six held capture files only. Concrete six-file clearance, issuer clearance, fresh initial admission and successful actual capture remain later steps; no new compiler/kernel endpoint.',
    'actual_retry_capture_performed':False,'actual_full_preparation_accepted':False,
    'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
own.update([HERE/'inventory.json',Path(checkpoint['path']),HERE/'tool-return.json',HERE/'commit-allowlist.txt'])
with (HERE/'commit-allowlist.txt').open('x')as f:f.write('\n'.join(sorted(str(p.relative_to(R))for p in own))+'\n')
print(json.dumps({'checkpoint':checkpoint,'inventory':inventory,'verified_source_metadata_files':len(pins),
    'verified_bytes':sum(sizes.values()),'finite_commit_paths':len(own),'full_port_complete':False},sort_keys=True))
