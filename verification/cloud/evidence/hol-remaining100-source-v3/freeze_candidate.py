"""Freeze source-only candidate and repository metadata; no live proof inputs."""
import hashlib
import json
import os
from pathlib import Path
import sys

OUT=Path(__file__).resolve().parent;C=OUT.parents[1];REPO=C.parent.parent
def deny(event,args):
    if event in ('subprocess.Popen','os.system','os.fork','os.posix_spawn'):raise AssertionError('no process')
    if event in ('open','os.scandir','os.listdir')and args and isinstance(args[0],(str,bytes,os.PathLike)):
        p=os.path.abspath(os.fsdecode(args[0]))
        assert not any(p==q or p.startswith(q+'/')for q in ('/workspace/.proof-native','/proc')),p
sys.addaudithook(deny)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def write(path,v):
    with path.open('x')as f:json.dump(v,f,indent=2,sort_keys=True);f.write('\n')
delta=json.loads((OUT/'delta.json').read_text())
pins=dict(delta['input_pins'])
names=['rebuild_hol_remaining100_v3.py','review_hol_remaining100_v3.py',
 'hol_remaining100_evidence_v3.py','hol_remaining100_toolchain_frame_v1.py',
 'test_hol_remaining100_v3.py','remaining100-linux-plan-v3.json',
 'hol-remaining100-toolchain-frame-v1.json','hol-remaining100-toolchain-provenance-v1.json',
 'HOL_REMAINING100_TOOLCHAIN_FRAME_V1.md']
for name in names:pins[str(C/name)]=sha(C/name)
for path in OUT.iterdir():
    assert path.is_file(),'unexpected pre-freeze directory'
    pins[str(path)]=sha(path)
for path,h in pins.items():assert Path(path).is_relative_to(REPO)and sha(Path(path))==h
snap=OUT/'sources';snap.mkdir()
for name in names:
    with (snap/name).open('xb')as f:f.write((C/name).read_bytes())
    assert sha(snap/name)==pins[str(C/name)]
files={str(Path(p).relative_to(REPO)):{'sha256':h,'bytes':Path(p).stat().st_size}for p,h in pins.items()}
for p in snap.iterdir():files[str(p.relative_to(REPO))]={'sha256':sha(p),'bytes':p.stat().st_size}
write(OUT/'manifest.json',{'schema':'hol_remaining100_source_v3_manifest','files':files,
 'source_only':True,'actual_current_toolchain_authentication':False,
 'proof_acceptance':False,'full_port_complete':False})
for path,h in pins.items():assert sha(Path(path))==h
write(OUT/'source-freeze.json',{'schema':'hol_remaining100_source_v3_freeze',
 'status':'source_only_candidate_pending_independent_peer_and_root_disposition',
 'source_files':{name:pins[str(C/name)]for name in names},
 'manifest_sha256':sha(OUT/'manifest.json'),'manifest_files':len(files),
 'delta_sha256':sha(OUT/'delta.json'),'pure_tests_log_sha256':sha(OUT/'pure-tests-run01.log'),
 'pure_tests':97,'pure_test_failures':0,'pure_test_errors':0,'blocked_actual_access_attempts':[],
 'all_repository_inputs_rehashed_unchanged':True,
 'actual_preflight_performed':False,'actual_current_toolchain_bytes_authenticated':False,
 'actual_producer_executed':False,'actual_completed_auditor_executed':False,
 'actual_proof_tools_executed':False,'proof_acceptance':False,'full_port_complete':False,
 'outstanding':['independent source peer review','root exact candidate disposition',
 'current selected full toolchain byte/membership/type/alias authentication',
 'separately reviewed outer launch and serial-slot/resource scheduling',
 'actual106-command proof execution','completed independent evidence audit']})
write(OUT/'delivery.json',{'schema':'hol_remaining100_source_v3_delivery',
 'source_freeze_sha256':sha(OUT/'source-freeze.json'),
 'manifest_sha256':sha(OUT/'manifest.json'),'source_files':{name:pins[str(C/name)]for name in names},
 'source_only':True,'actual_execution':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'source_freeze_sha256':sha(OUT/'source-freeze.json'),
 'manifest_sha256':sha(OUT/'manifest.json'),'delivery_sha256':sha(OUT/'delivery.json'),
 'manifest_files':len(files),'source_files':{name:pins[str(C/name)]for name in names}},sort_keys=True))
