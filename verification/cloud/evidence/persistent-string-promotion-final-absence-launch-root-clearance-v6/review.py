"""Finite root source review; does not invoke either top-level launch helper."""
import argparse,ast,datetime,hashlib,json
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--peer-path',required=True);p.add_argument('--peer-sha256',required=True);a=p.parse_args()
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';O=E/'persistent-string-promotion-final-absence-root-launch-v6';H=E/'persistent-string-promotion-final-absence-source-setup-v6';checked={}
def read(p,d=None):
 p=Path(p);assert p.stat().st_size<=16*2**20;raw=p.read_bytes();s=hashlib.sha256(raw).hexdigest();assert d is None or d==s,(str(p),d,s);assert str(p)not in checked or checked[str(p)]==s;checked[str(p)]=s;return raw
def doc(p,d=None):return json.loads(read(p,d))
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
manifest=doc(O/'source-manifest.json','87e8098847ba23e0d394e314fd09ebc34b57cb1aec4abf14d10db930de66509b');assert len(manifest['files'])==manifest['file_count']==21
for path,digest in manifest['files'].items():read(path,digest)
freeze=doc(O/'source-freeze.json','6f7d53a0bcb2d73bb3aa0346820fe0c38bd47f106b0aaa01eb94f8cebfc52216');assert freeze['manifest']==ref(O/'source-manifest.json') and freeze['source_checks']==43
peer=doc(a.peer_path,a.peer_sha256);assert peer['source_review_passed']is True and peer['blocking_findings']==[] and peer['proof_acceptance']is peer['full_port_complete']is False
for path,digest in peer['checked_files'].items():read(path,digest)
generator=read(H/'build-launch-source.py','e15cd7c920d6a130d90b203227e2c968fd317aa93d178dc73b7cd0a22955c31f');ns={'__name__':'_root_source_only','__file__':str(H/'build-launch-source.py')};exec(compile(generator,str(H/'build-launch-source.py'),'exec'),ns)
params=doc(H/'parameters.resolved.json','f26841f672985f542359d142f0f54df778c8eecefd52f80e10c790abca312a7a');assert params=={'root_source_review_sha256':'f290e12958238a7338126ba2ed887b47edc79e0861d41fa8268ec7db4e098206','actual_capture_acceptance_sha256':'b0855bf10f00e5787264921cbf4f040e18da320ae973ebc09008d8621c3b449a','prepared_result_sha256':'2ddfd6407c5295ea7f1a729f906b8ca6d0e6dc5d4b54f374ac92f8ae480c412d'}
generation=doc(O/'source-generation.json');assert generation['parameters']==ref(H/'parameters.resolved.json')
for name,digest in ns['BASELINES'].items():
 old=read(ns['OLD']/name,digest);expected,conservation=ns['render'](name,old,params);actual=read(O/name,generation['sources'][name]['sha256']);assert actual==expected and generation['conservation'][name]==conservation
 before={n.name:ast.get_source_segment(old.decode(),n)for n in ast.parse(old).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))};after={n.name:ast.get_source_segment(actual.decode(),n)for n in ast.parse(actual).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))};assert before==after and len(before)==(2 if name=='issue-request.py'else 4)
assert freeze['issue_source']==ref(O/'issue-request.py') and freeze['confirm_source']==ref(O/'confirm-scan.py')
collector=doc(C/'persistent-string-promotion-final-absence-root-source-review-v5.json',params['root_source_review_sha256']);assert collector['source_review_passed']is True and collector['blocking_findings']==[]
accepted=doc(C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v6.json',params['actual_capture_acceptance_sha256']);assert accepted['actual_full_preparation_accepted']is True and accepted['actual_tool_terminal_collected']is True and accepted['actual_tool_terminal_exit_code']==0 and accepted['proof_acceptance']is accepted['full_port_complete']is False
prepared=doc(E/'persistent-string-promotion-boundary-bindings-v6/preparation-result.json',params['prepared_result_sha256']);assert accepted['preparation_result']==ref(E/'persistent-string-promotion-boundary-bindings-v6/preparation-result.json')
assert prepared['post_disposition_sessions']==[35992,46479,64642,72360,73700,87689] and len(prepared['leaders'])==467 and len(prepared['required_absent_pids'])==42
assert not (C/'persistent-string-promotion-final-absence-root-disposition-v6.json').exists() and not (E/'persistent-string-promotion-final-absence-v6').exists()
read(Path(__file__).resolve())
record={'schema':'persistent_string_promotion_final_absence_launch_root_source_review_v6','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'checked_files':dict(sorted(checked.items())),'independent_review':ref(a.peer_path),'issue_source':ref(O/'issue-request.py'),'confirm_source':ref(O/'confirm-scan.py'),'all_six_helper_definitions_byte_identical':True,'exact_frozen_predecessor_derivation_verified':True,'actual_capture_acceptance':ref(C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v6.json'),'source_review_passed':True,'blocking_findings':[],'actual_scan_or_activation':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
raw=(json.dumps(record,sort_keys=True,indent=2,allow_nan=False)+'\n').encode();out=C/'persistent-string-promotion-final-absence-launch-root-source-review-v6.json';out.open('xb').write(raw);print(json.dumps({'root_review':{'path':str(out),'sha256':hashlib.sha256(raw).hexdigest()},'checked_files':len(checked),'source_review_passed':True,'full_port_complete':False}))
