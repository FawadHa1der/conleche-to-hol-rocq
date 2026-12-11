"""Seal the inert generator only, with all three actual inputs unresolved."""
import hashlib,json
from pathlib import Path
H=Path(__file__).resolve().parent;E=H.parent
def ref(p):
 b=p.read_bytes();assert len(b)<=16*1024**2;return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def main():
 checks=json.loads((H/'source-checks.json').read_text());assert checks['total']==52
 pending=json.loads((H/'parameters.pending.json').read_text());assert len(pending)==3 and all(v is None for v in pending.values())
 files={str(p):ref(p)for p in H.iterdir()if p.is_file()}
 for p,sha in checks['checked_source_files'].items():
  record=ref(Path(p));assert record['sha256']==sha;files[p]=record
 for p in [E/'persistent-string-promotion-final-absence-source-setup-v6/build-launch-source.py',E/'persistent-string-promotion-final-absence-source-v6/manifest.json',E/'persistent-string-promotion-final-absence-source-v6/freeze.json',E/'persistent-string-promotion-boundary-preparation-acceptance-contract-v9.json']:files[str(p)]=ref(p)
 manifest={'schema':'persistent_string_promotion_final_absence_launch_setup_v7_manifest_v1','generator':ref(H/'build-launch-source.py'),'files':files,'file_count':len(files),'author_checks':52,'actual_parameters':pending,'only_generator_reviewable':True,'operational_sources_generated':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
 with(H/'setup-manifest.json').open('x')as f:json.dump(manifest,f,indent=2,sort_keys=True);f.write('\n')
 print(json.dumps({'generator':manifest['generator'],'manifest':ref(H/'setup-manifest.json'),'author_checks':52,'file_count':len(files),'full_port_complete':False}))
if __name__=='__main__':main()
