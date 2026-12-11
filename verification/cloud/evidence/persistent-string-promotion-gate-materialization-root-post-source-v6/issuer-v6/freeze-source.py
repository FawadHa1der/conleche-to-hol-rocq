"""Freeze finite source and metadata only; no runtime helper invocation."""
import hashlib,json,stat
from pathlib import Path
HERE=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-gate-materialization-root-post-source-v6/issuer-v6')
def digest(raw):return hashlib.sha256(raw).hexdigest()
def enc(value):return(json.dumps(value,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
checks=json.loads((HERE/'final-source-checks.json').read_bytes())
assert checks['source_review_passed']is True and checks['check_count']==79
pins=dict(checks['checked_files'])
for name in ('check-final-source.py','generation-tool-return.json','source-context.json','final-source-checks.json','check-tool-return.json','freeze-source.py'):
    p=HERE/name;pins[str(p)]=digest(p.read_bytes())
total=0
for name,sha in pins.items():
    p=Path(name);s=p.lstat()
    assert stat.S_ISREG(s.st_mode)and s.st_nlink==1 and p.resolve(strict=True)==p and 0<s.st_size<=16*2**20
    raw=p.read_bytes();assert digest(raw)==sha;total+=len(raw)
false={'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
manifest={'schema':'persistent_string_promotion_gate_materialization_request_issuer_source_manifest_v6','files':dict(sorted(pins.items())),'file_count':len(pins),'total_bytes':total,**false}
mraw=enc(manifest);mpath=HERE/'source-manifest.json'
freeze={'schema':'persistent_string_promotion_gate_materialization_request_issuer_source_freeze_v6','source_manifest':{'path':str(mpath),'sha256':digest(mraw)},'candidate_sha256':'e854952a3bd9a894094eae69a5564e8bce5d011faf04e7701aeb9a3bf4ad0baf','author_source_check_count':79,'final_source_checks':{'path':str(HERE/'final-source-checks.json'),'sha256':digest((HERE/'final-source-checks.json').read_bytes())},'literal_substitution_rules':14,'literal_substitution_occurrences':15,'unchanged_definitions':['doc','ref','save'],'generated_issuer_executed':False,**false}
fraw=enc(freeze);fpath=HERE/'source-freeze.json'
assert not mpath.exists()and not mpath.is_symlink()and not fpath.exists()and not fpath.is_symlink()
with mpath.open('xb')as f:f.write(mraw)
with fpath.open('xb')as f:f.write(fraw)
print(json.dumps({'source_manifest':{'path':str(mpath),'sha256':digest(mraw)},'source_freeze':{'path':str(fpath),'sha256':digest(fraw)},'file_count':len(pins),'total_bytes':total,**false},sort_keys=True))
