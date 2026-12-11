"""Freeze finite collector source and its existing source interfaces."""
import hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-final-absence-source-v6';OLD=E/'persistent-string-promotion-final-absence-source-v5'
def ref(p):
 b=p.read_bytes();assert len(b)<=16*1024**2;return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def save(n,v):
 with(H/n).open('x')as f:json.dump(v,f,indent=2,sort_keys=True);f.write('\n')
 return ref(H/n)
def main():
 checks=json.loads((H/'source-checks.json').read_text());assert checks['total']==49 and all(r['passed']for r in checks['checks'])
 owned=sorted(p for p in H.iterdir()if p.is_file())
 deps=[OLD/n for n in ('collector.py','build-source.py','test-source.py','command-template.json','root-disposition-template.json','terminal-collection-contract.json')]
 deps += [C/'persistent-string-promotion-final-absence-root-source-review-v5.json',E/'persistent-string-promotion-boundary-preparation-acceptance-contract-v9.json',E/'persistent-string-promotion-recovery-gate-source-v10/recovery_operational_v10.py',E/'persistent-string-promotion-recovery-gate-source-v11/recovery_operational_v11.py',E/'hol-remaining100-success-portable-outer-source-v2/launcher.py',E/'hol-remaining100-success-portable-source-v2/worker.py',E/'guard-hol-remaining100-completed-audit-v3.py',E/'launch-persistent-string-promotion-actual-v6.py',C/'linux_job.py',E/'hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py']
 records={str(p):ref(p)for p in owned+deps}
 assert records[str(E/'persistent-string-promotion-boundary-preparation-acceptance-contract-v9.json')]['sha256']=='c1ee8589d378819348a9ef8636e57e041a3674981dcb237ee54c0b80541fb231'
 manifest=save('manifest.json',{'schema':'persistent_string_promotion_final_absence_source_v6_manifest_v1','checked_files':{p:r['sha256']for p,r in records.items()},'file_metadata':records,'owned_files':[str(p)for p in owned],'source_only':True,'actual_scan_or_activation':False,'proof_acceptance':False,'full_port_complete':False})
 freeze=save('freeze.json',{'schema':'persistent_string_promotion_final_absence_source_v6_freeze_v1','manifest':manifest,'collector':ref(H/'collector.py'),'checked_files_count':len(records),'author_checks':49,'root_source_review':{'path':str(C/'persistent-string-promotion-final-absence-root-source-review-v6.json'),'sha256':None},'source_review_clearance_claimed':False,'actual_scan_or_activation':False,'proof_acceptance':False,'full_port_complete':False})
 print(json.dumps({'collector':ref(H/'collector.py'),'manifest':manifest,'freeze':freeze,'checked_files_count':len(records),'author_checks':49,'full_port_complete':False}))
if __name__=='__main__':main()
