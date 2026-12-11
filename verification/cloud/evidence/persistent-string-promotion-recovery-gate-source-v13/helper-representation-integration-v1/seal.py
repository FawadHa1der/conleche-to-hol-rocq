"""Exclusive finite source/metadata freeze after concrete derivation and checks."""
import hashlib,json,pathlib
H=pathlib.Path(__file__).parent
def sha(raw):return hashlib.sha256(raw).hexdigest()
def encode(v):return (json.dumps(v,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
checks=json.loads((H/'concrete-source-checks.json').read_text());assert checks['checks_passed']==len(checks['checks']) and checks['checks_passed']>0
params=json.loads((H/'parameters.json').read_text())
files={}
for p in sorted(H.iterdir()):
    assert p.is_file()and not p.is_symlink()and p.stat().st_size<=16*2**20
    assert p.suffix in ('.py','.json','.md','.txt')
    files[str(p)]=sha(p.read_bytes())
for p,h in checks['checked_files'].items():
    raw=pathlib.Path(p).read_bytes();assert len(raw)<=16*2**20 and sha(raw)==h;files[p]=h
assert files[checks['source']['path']]==checks['source']['sha256']
manifest={'schema':'promotion_v13_historical_helper_source_manifest_v1','source':checks['source'],'provider_sources':params,'files':files,
 'source_review_passed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
manifest_path=H/'source-manifest.json';raw=encode(manifest)
with manifest_path.open('xb')as f:f.write(raw)
freeze={'schema':'promotion_v13_historical_helper_source_freeze_v1','selected_source':checks['source'],'manifest':{'path':str(manifest_path),'sha256':sha(raw)},
 'file_count':len(files),'checks_passed':checks['checks_passed'],'actual_runtime_performed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
freeze_path=H/'source-freeze.json';raw=encode(freeze)
with freeze_path.open('xb')as f:f.write(raw)
print(json.dumps({'source':checks['source'],'manifest':freeze['manifest'],'freeze':{'path':str(freeze_path),'sha256':sha(raw)},'file_count':len(files)},sort_keys=True))
