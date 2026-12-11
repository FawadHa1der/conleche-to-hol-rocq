"""Seal only bounded owned source and retained metadata; never runtime payloads."""
from pathlib import Path
import hashlib,json
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-recovery-gate-source-v13/routes'
def read(p):
 p=Path(p);assert p.is_relative_to(C)and not p.is_symlink()and p.is_file()and p.stat().st_size<=16*2**20
 return p.read_bytes()
def digest(p):return hashlib.sha256(read(p)).hexdigest()
def emit(name,value):
 raw=(json.dumps(value,sort_keys=True,indent=2)+'\n').encode();p=H/name
 with p.open('xb')as f:f.write(raw)
 return {'path':str(p),'sha256':hashlib.sha256(raw).hexdigest()}
def main():
 report=json.loads(read(H/'final-source-checks.json'));assert report['checks_passed']==55
 source=report['candidate'];assert source['sha256']=='101d3facab7193a1fa7af0dd04b32071ffef27af36b83ad5dd56221698ea16b6'and digest(source['path'])==source['sha256']
 files=dict(report['checked_source_and_retained_json'])
 for ref in json.loads(read(H/'PARAMETERS.resolved.json')).values():
  assert type(ref)is dict and set(ref)=={'path','sha256'}and digest(ref['path'])==ref['sha256'];files[ref['path']]=ref['sha256']
 for p in sorted(H.rglob('*')):
  if p.is_file():files[str(p)]=digest(p)
 for p,h in files.items():assert digest(p)==h
 manifest=emit('source-manifest.json',{'schema':'promotion_v13_operational_history_source_manifest_v1','selected_source':source,'files':dict(sorted(files.items())),'source_only':True,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
 freeze=emit('source-freeze.json',{'schema':'promotion_v13_operational_history_source_freeze_v1','manifest':manifest,'source':source,'file_count':len(files),'checks_passed':55,'blocking_findings':[],'source_only':True,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
 print(json.dumps({'manifest':manifest,'freeze':freeze,'source':source,'file_count':len(files),'checks_passed':55,'full_port_complete':False},sort_keys=True))
if __name__=='__main__':main()
