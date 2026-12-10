"""Root source review finalization; never opens operational gate inputs."""
import ast,datetime,hashlib,json,os
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-gate-materialization-source-v1'
P=E/'persistent-string-promotion-gate-materialization-lifecycle-independent-source-v1'
checked={}
def read(p,d=None):
    p=Path(p);p=p if p.is_absolute() else R/p
    assert p.stat().st_size<=64*2**20
    b=p.read_bytes();s=hashlib.sha256(b).hexdigest();assert d is None or s==d,(str(p),s,d)
    assert str(p)not in checked or checked[str(p)]==s;checked[str(p)]=s;return b
def doc(p,d=None):return json.loads(read(p,d))
def reference(p):return {'path':str(p),'sha256':checked[str(p)]}
peerp=C/'persistent-string-promotion-gate-materialization-independent-source-review-v1.json'
peer=doc(peerp,'3b270c3072021377b2f11cf8fcf4ce290d3e3b52c6b00b53e3830535a040bf6a')
assert peer['source_review_passed']is True and peer['blocking_findings']==[]
assert peer['independent_source_check_count']==110 and peer['independent_fictional_lifecycle_check_count']==24
assert peer['reproduced_author_protocol_check_count']+peer['reproduced_author_attestation_check_count']+peer['reproduced_author_source_template_check_count']==141
for p,d in peer['checked_files'].items():read(p,d)
for key in ('source_candidate','source_manifest','source_freeze','contract','acceptance_contract_binding','preparation_acceptance_contract'):
    v=peer[key];read(v['path'],v['sha256'])
manifest=doc(H/'manifest.json','28dbe8805f28906d2b53c0e1f3f2fceb6da5279ed6bacc2f81d09df67038996e')
assert len(manifest['files'])==64
for v in manifest['files']:assert len(read(v['path'],v['sha256']))==v['bytes']
doc(P/'manifest.json','2524d141ec3e2fbda8ed8b65af1551a0cd9b7a363332129b7748d3ea3bd3995f')
doc(P/'freeze.json','eb3c8e69fa828a3a06a374d48299c81efbe04303d908dc952da39799d1a1cf31')
doc(E/'persistent-string-promotion-gate-materialization-independent-source-freeze-collection-v1.json','946cb0cc7d6f9406b786c5128d35fae0edf81abeedb5b95ff5936141a492162a')
read(E/'persistent-string-promotion-gate-materialization-source-freeze-collection-v1.json')
read(E/'persistent-string-promotion-gate-materialization-acceptance-contract-binding-tool-collection-v1.json')
source=read(H/'materialize.py','8bc23aad9e98ace228a766693bf2c76033358b9d951a83db7becfc019e02ceb4')
base=read(E/'persistent-string-promotion-boundary-preparation-source-v2/prepare.py','abe2a23f09e92eaec8ee745ecf2c07c2040fde81b517ea5c5b389df86595149e')
defs=lambda s:{n.name:ast.dump(n,include_attributes=False) for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
a,b=defs(base),defs(source);conservation=doc(H/'reader-conservation.json')
assert len(conservation['conserved_definitions'])==21 and all(a[n]==b[n] for n in conservation['conserved_definitions'])
writer=doc(H/'command-template.json','603045799c8fe526709b8188846f925dd3e7cc536f47b8131001504a055889a9')
guard=doc(H/'guard-command-template.json','9a503df6d5db5c1e4ea3d55101b4962553df06f7f6f0fb543896663186946311')
loader=read(E/'hol-completed-audit-failure-preservation-source-v1/exact-source-dispatch-guard.py.txt','3a849524ca01835662229b06f66dd545f70bba0bdf99bf752fcf912083aad694').decode()
for template in (writer,guard):
    assert len(template['argv'])==9 and template['argv'][-1]is None and template['argv'][4]==loader
    assert template['execution_authorization']is False and template['compiler_launch_authorized']is False and template['full_port_complete']is False
assert guard['argv'][5]==str(E/'run-persistent-string-promotion-guard-v9.py') and guard['argv'][6]=='bd1b969ba85194df0a5438fa0d7ac7d62ada4ec83686f38e2dbb946b3b13823e'
request=doc(H/'root-request-template.json');contract=doc(H/'terminal-collection-contract.json')
assert len(request)==15 and len(contract['successful_outcome_fields'])==25 and len(contract['collection_fields'])==11
for p in (E/'persistent-string-promotion-gate-materialization-v1',C/'persistent-string-promotion-gate-materialization-root-request-v1.json',E/'persistent-string-promotion-boundary-bindings-v9/root-one-shot-gate.json'):
    assert not p.exists() and not p.is_symlink()
record={'schema':'persistent_string_promotion_gate_materialization_root_source_review_v1','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source':reference(H/'materialize.py'),'independent_source_review':reference(peerp),'checked_files':dict(sorted(checked.items())),'source_review_passed':True,'blocking_findings':[],'root_read_complete_source_and_contract':True,'conserved_capture_helpers':21,'author_checks_reproduced_by_peer':141,'independent_checks':134,'scope':'Source only. Full original and expanded boundary validations, all physical inputs and both complete passes remain mandatory. Actual root preparation and boundary terminal attestations precede writer request. The writer never dispatches the guard; root must verify actual complete terminal and exact gate before guard dispatch within unchanged freshness interval.','execution_authorization':False,'actual_gate_materialization_accepted':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
p=C/'persistent-string-promotion-gate-materialization-root-source-review-v1.json';raw=(json.dumps(record,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
with p.open('xb')as f:f.write(raw);f.flush();os.fsync(f.fileno())
print(json.dumps({'root_review':{'path':str(p),'sha256':hashlib.sha256(raw).hexdigest()},'checked_files':len(checked),'source_only':True,'full_port_complete':False}))
