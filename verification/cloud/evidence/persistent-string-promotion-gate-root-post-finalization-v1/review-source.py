"""Root source clearance for the bounded post-writer metadata helper."""
import datetime,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-gate-materialization-root-post-source-v1';checked={}
def raw(p,d=None):
    p=Path(p);assert p.stat().st_size<=64*2**20;b=p.read_bytes();s=hashlib.sha256(b).hexdigest();assert d is None or s==d;(checked.setdefault(str(p),s)==s)or(_ for _ in ()).throw(ValueError('conflict'));return b
def doc(p,d=None):return json.loads(raw(p,d))
candidatep=C/'persistent-string-promotion-gate-materialization-root-post-source-candidate-v1.json';candidate=doc(candidatep,'dcff2a24b6a4261bfbd4cb9303c9b2b416949752d81ac37a2e8725c282c0b033')
assert len(candidate['checked_files'])==19 and candidate['fictional_check_count']==44 and candidate['all_fictional_checks_passed']is True
for p,d in candidate['checked_files'].items():raw(p,d)
doc(E/'persistent-string-promotion-gate-materialization-root-post-source-freeze-collection-v1.json','6056bb0bf8aba0527344874d78635151e278f87affb27673e1c3fa35196c9db4')
source=raw(H/'review.py','5d4d7081247cea6ed75beeaad399f9d49b0847baf71569e8f491c6f12ae786c1')
raw(H/'CONTRACT.md','77d700c7220165bce5907937333f7346bf7bd63aceb6500926188ead3df8503f')
command=doc(H/'command-template.json','b1d27c89067f0dd853aaf51015e02adb3490e9a1172445b585f3f75b162c5259')
loader=raw(E/'hol-completed-audit-failure-preservation-source-v1/exact-source-dispatch-guard.py.txt','3a849524ca01835662229b06f66dd545f70bba0bdf99bf752fcf912083aad694').decode()
assert len(command['argv'])==10 and command['argv'][-2:]==[None,None] and command['argv'][4]==loader and command['argv'][5:8]==[str(H/'review.py'),hashlib.sha256(source).hexdigest(),hashlib.sha256(source).hexdigest()]
assert command['execution_authorization']is False and command['compiler_launch_authorized']is False
for p in [C/'persistent-string-promotion-gate-materialization-root-actual-acceptance-v1.json',E/'persistent-string-promotion-gate-materialization-root-post-v1']:
    assert not p.exists()and not p.is_symlink()
record={'schema':'persistent_string_promotion_gate_root_post_root_source_review_v1','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'checked_files':dict(sorted(checked.items())),'source_review_passed':True,'blocking_findings':[],'root_read_complete_source_contract_and_command':True,'fictional_source_checks':44,'scope':'Metadata-only root post-writer verification. Full11 actual terminal, both complete journals, all output hashes, exact gate/result and unchanged history must pass. Does not rerun physical payload reads or production proof predicates. Writes exclusive acceptance and inert guard request only; root must observe actual successful helper terminal before dispatch. Existing120s gate freshness remains unchanged.','execution_authorization':False,'actual_gate_materialization_accepted':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
p=C/'persistent-string-promotion-gate-materialization-root-post-root-source-review-v1.json';b=(json.dumps(record,sort_keys=True,indent=2,allow_nan=False)+'\n').encode();p.open('xb').write(b);print(json.dumps({'root_source_review':{'path':str(p),'sha256':hashlib.sha256(b).hexdigest()},'checked_files':len(checked),'full_port_complete':False}))
