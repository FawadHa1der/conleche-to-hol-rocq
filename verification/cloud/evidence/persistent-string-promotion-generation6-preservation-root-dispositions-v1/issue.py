"""Root final preservation disposition from exact actual and independent evidence."""
import datetime,hashlib,json,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
def doc(p,h=None):
 p=Path(p);b=p.read_bytes();s=hashlib.sha256(b).hexdigest();assert h is None or h==s,(str(p),s,h)
 return json.loads(b),{'path':str(p),'sha256':s}
assert len(sys.argv)==2
peer,pref=doc(C/'persistent-string-promotion-generation6-preservation-independent-actual-review-v1.json',sys.argv[1])
root,rref=doc(C/'persistent-string-promotion-generation6-preservation-root-actual-review-v1.json','563ecd8e55fd038c4b3a535178bfd225ee84935c0b84e14fc14518a9e7fed92c')
manifest,mref=doc(E/'persistent-string-promotion-failure-v6/archive-manifest.json',root['archive_manifest_sha256'])
assert set(peer)==set('schema reviewer recorded_utc failed_collection whole_generation_manifest whole_generation_preserved originals_unchanged preservation_collections checked_files usable_as_origin proof_acceptance full_port_complete blocking_findings'.split())
assert peer['schema']=='persistent_string_promotion_later_failure_preservation_review_v7' and peer['reviewer']!='root' and peer['blocking_findings']==[]
assert peer['whole_generation_manifest']==mref and peer['whole_generation_preserved']is peer['originals_unchanged']is True
assert root['whole_failed_generation_preserved']is root['originals_unchanged_during_preservation']is True
for d in (root,peer,manifest):assert d['proof_acceptance']is d['full_port_complete']is False
assert peer['usable_as_origin']is manifest['usable_as_origin']is False
failed,fref=doc(E/'persistent-string-promotion-gate-materialization-root-launch-v6/guard-tool-terminal-collection.json','e4be7f068e6f13bebb742edfb900c18d36864eeca0fbd31e780c1d93cde9c3ab')
success,sref=doc(E/'persistent-string-promotion-generation6-preservation-actual-v1/tool-terminal-collection.json','5b45a79f193e9004ea888d973f28757480c5c4839f92c9636e9c4083f3fa22dd')
assert failed['session_id']==70628 and failed['tool_result']['exit_code']==1 and success['session_id']==20696 and success['tool_result']['exit_code']==0
assert peer['failed_collection']==fref and peer['preservation_collections']==[sref]
for v in (fref,sref,mref,rref):assert peer['checked_files'][v['path']]==v['sha256']
assert root['archive']==manifest['archive'] and root['archive_digest_rechecked']is True and root['archive_independently_decoded_by_root']is False
assert root['per_poll_local_recorded_utc_available']is True and root['per_poll_clock_chronology_claimed']is True
assert manifest['archive']['sha256']=='4ff6cd1dfdd2616712baccdf905d72029bbcadb97155f1ec2265d909668feb19'
for p,h in peer['checked_files'].items():assert hashlib.sha256(Path(p).read_bytes()).hexdigest()==h,p
assert peer['checked_files'][manifest['archive']['path']]==manifest['archive']['sha256']
record={'schema':'persistent_string_promotion_later_failure_preservation_v7','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'failed_session':70628,'failed_collection':fref,'whole_generation_manifest':mref,'whole_generation_preserved':True,'originals_unchanged':True,'usable_as_origin':False,'preserved_by_sessions':[20696],'independent_review':pref,'proof_acceptance':False,'full_port_complete':False}
p=C/'persistent-string-promotion-generation6-failure-preservation-root-disposition-v1.json'
with p.open('x')as f:json.dump(record,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'disposition':{'path':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest()},'full_port_complete':False}))
