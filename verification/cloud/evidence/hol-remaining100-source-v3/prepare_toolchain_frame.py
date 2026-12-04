"""Derive expected frame from repository records only; never read live prefix."""
from pathlib import Path, PurePosixPath
import hashlib
import json
import stat
import sys

ROOT=Path(__file__).absolute().parents[4]; C=ROOT/'verification/cloud'
OUT=Path(__file__).absolute().parent
def deny(event,args):
    if event in ('open','os.scandir','os.listdir') and args and isinstance(args[0],(str,bytes)):
        if '/workspace/.proof-native' in str(args[0]):raise AssertionError('live prefix access forbidden')
    if event in ('subprocess.Popen','os.system','os.fork','os.posix_spawn'):raise AssertionError('execution forbidden')
sys.addaudithook(deny)
pins={}
def read(p):
    p=Path(p);assert p.is_relative_to(C)
    b=p.read_bytes();h=hashlib.sha256(b).hexdigest()
    assert str(p) not in pins or pins[str(p)]==h
    pins[str(p)]=h;return b
def js(p):return json.loads(read(p))
def write(p,value):
    with p.open('x')as f:json.dump(value,f,indent=2,sort_keys=True);f.write('\n')

ready=js(C/'linux-toolchain-ready-v1.json')
inv_path=C/'linux-full-toolchain-inventory-v1.json';inv=js(inv_path)
assert pins[str(inv_path)]==ready['inventory']['sha256']=='d84dda8a18059465e9424b3c8cd5acc0cb32756962ca1260806c7faab7302c25'
assert len(inv['sha256'])==ready['inventory']['files']==9733
assert inv['prefix']==ready['prefix']=='/workspace/.proof-native/opam/conleche-linux'
prefix=PurePosixPath(inv['prefix'])
review=js(C/'linux-install-independent-review-v4.json')
js(C/'linux-install-integrity-observations-v1.json')
prepared=js(C/'toolchain-logs/install-linux-frozen-v4.sh.prepared.json')
installer=C/'toolchain-logs/install-linux-frozen-v4.sh';read(installer)
assert pins[str(installer)]==prepared['sha256']==ready['successful_script']['sha256']
assert review['files_sha256'][ready['successful_script']['path']]==prepared['sha256']
for name,h in prepared['inputs'].items():assert hashlib.sha256(read(C/name)).hexdigest()==h
for attempt in ready['attempts']:
    for name,h in attempt['files_sha256'].items():
        path=ROOT/attempt['evidence_directory']/name
        assert hashlib.sha256(read(path)).hexdigest()==h
    assert int(read(ROOT/attempt['evidence_directory']/'exit-status'))==attempt['exit_status']
success=[x for x in ready['attempts']if x['exit_status']==0]
assert len(success)==2
packages={}
for line in read(ROOT/success[-1]['evidence_directory']/'installed-packages.txt').decode().splitlines():
    if not line or line.startswith('#'):continue
    name,version=line.split();assert name not in packages;packages[name]=version
for name,version in ready['required_versions'].items():assert packages[name]==version
old=js(C/'linux-rocq-toolchain-inventory-v1.json')
assert all(inv['sha256'][name]==h for name,h in old['sha256'].items())

diag=C/'evidence/hol-remaining100-toolchain-membership-diagnosis-v1'
manifest=js(diag/'manifest.json')
for name in ('prefix-before-metadata.json','prefix-after-metadata.json',
             'selected-static32-result.json','membership-mismatches.json','diagnosis.json'):
    assert hashlib.sha256(read(diag/name)).hexdigest()==manifest['files'][name]['sha256']
metadata=js(diag/'prefix-before-metadata.json')
assert metadata==js(diag/'prefix-after-metadata.json')
static=js(diag/'selected-static32-result.json')
frame_files={};dirs=[]
for root,entries in metadata['roots'].items():
    for rel,(kind,target) in entries.items():
        lexical=PurePosixPath(root)/rel
        name=str(lexical.relative_to(prefix))
        canonical=str(PurePosixPath(target).relative_to(prefix))
        if kind==stat.S_IFDIR:
            assert canonical==name;dirs.append(name);continue
        assert kind in (stat.S_IFREG,stat.S_IFLNK)
        identity=metadata['path_identities'][str(lexical)][0]
        assert identity[2]==kind
        frame_files[name]={'kind':'regular'if kind==stat.S_IFREG else'symlink',
            'canonical_relative':canonical,'link_target':identity[3],
            'sha256':inv['sha256'][name]}
assert set(frame_files)==set(inv['sha256'])
assert sum(x['kind']=='symlink'for x in frame_files.values())==5
derived_dirs={str(p)for name in inv['sha256']for p in PurePosixPath(name).parents if str(p)not in ('.','bin','lib')}
assert set(dirs)==derived_dirs and len(dirs)==202
overlap={str(PurePosixPath(p).relative_to(prefix)):h for p,h in static['inputs'].items()
         if PurePosixPath(p).is_relative_to(prefix)and str(PurePosixPath(p).relative_to(prefix))in inv['sha256']}
assert len(overlap)==2542 and all(inv['sha256'][n]==h for n,h in overlap.items())
for row in frame_files.values():
    target=frame_files[row['canonical_relative']]
    assert target['kind']=='regular'and target['sha256']==row['sha256']
provenance={
 'schema':'hol_remaining100_toolchain_provenance_v1',
 'scope':'Retained installation hashes plus current metadata selection; no new current payload authentication.',
 'prefix':str(prefix),'input_pins':pins.copy(),
 'installation_inventory':{'path':str(inv_path),'sha256':pins[str(inv_path)],'entries':9733},
 'installer':{'path':str(installer),'sha256':pins[str(installer)],'successful_recorded_runs':2},
 'recorded_required_versions':ready['required_versions'],
 'independent_installer_review_scope':'Source design/integrity only; does not itself certify actual installed bytes.',
 'current_metadata_origin':str(diag/'prefix-before-metadata.json'),
 'payload_set_matches_retained_current_metadata':True,
 'historical_static_bin_lib_overlap':2542,'historical_overlap_hashes_match':True,
 'historical_alias_identity_recorded_by_install_inventory':False,
 'selected_alias_type_and_target_basis':'Explicit current metadata-derived selection, not invented historical alias evidence.',
 'current_full_payload_hash_capture':None,'current_full_payload_authentication':False,
 'proof_acceptance':False,'full_port_complete':False}
provenance_path=C/'hol-remaining100-toolchain-provenance-v1.json';write(provenance_path,provenance)
provenance_sha=hashlib.sha256(read(provenance_path)).hexdigest()
frame={
 'schema':'hol_remaining100_selected_toolchain_frame_v1','prefix':str(prefix),
 'roots':['bin','lib'],'directories':sorted(dirs),'files':frame_files,
 'installation_inventory':{'path':str(inv_path),'sha256':pins[str(inv_path)]},
 'provenance':{'path':str(provenance_path),'sha256':provenance_sha},
 'historical_alias_identity_claimed':False,'current_full_payload_authentication':False,
 'actual_payload_capture':None,'proof_acceptance':False,'full_port_complete':False}
frame_path=C/'hol-remaining100-toolchain-frame-v1.json';write(frame_path,frame)
for name,h in pins.items():assert hashlib.sha256(Path(name).read_bytes()).hexdigest()==h
write(OUT/'frame-preparation-checks.json',{'schema':'hol100_v3_repo_only_frame_preparation',
 'input_pins':pins,'frame_sha256':hashlib.sha256(frame_path.read_bytes()).hexdigest(),
 'payload_paths':9733,'regular_files':9728,'aliases':5,'directories':202,
 'historical_overlap':2542,'inputs_unchanged':True,'actual_prefix_payload_access':False,
 'actual_producer_or_auditor':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'frame_sha256':hashlib.sha256(frame_path.read_bytes()).hexdigest(),
 'provenance_sha256':provenance_sha,'provenance_inputs':len(provenance['input_pins'])}))
