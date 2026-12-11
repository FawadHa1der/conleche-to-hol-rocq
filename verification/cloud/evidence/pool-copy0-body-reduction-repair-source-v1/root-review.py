"""Root proof-body source review; no compiler, promotion or runtime action."""
import argparse,datetime,difflib,hashlib,json
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--peer-path',required=True);p.add_argument('--peer-sha256',required=True);a=p.parse_args()
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';H=C/'evidence/pool-copy0-body-reduction-repair-source-v1';checked={}
def read(p,d=None):
 p=Path(p);b=p.read_bytes();s=hashlib.sha256(b).hexdigest();assert d is None or s==d,(str(p),s,d);checked[str(p)]=s;return b
def doc(p,d=None):return json.loads(read(p,d))
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
freeze=doc(H/'freeze.json','bed6fad49f0f8c02e127367d553e7bc7992e2d912d5881698740a3b069503594')
for p,d in {**freeze['files'],**freeze['reference_sources']}.items():read(p,d)
before=read(H/'before/AguaLArenaPoolCopy0.v','31b28fa5d3ce18ed663188c376c601727b74afc568075b0997d8c0092a0dc280').decode();after=read(H/'after/AguaLArenaPoolCopy0.v','51671305ba1c9b5ea92a060a8461e0be228f1f1f839b5f25d3ea70dd1f6a564d').decode()
anchor='Theorem pool_copy0_body_success ';i=before.index('Proof.',before.index(anchor));j=before.index('Qed.',i);ai=after.index('Proof.',after.index(anchor));aj=after.index('Qed.',ai)
assert before[:i]==after[:ai]and before[j:]==after[aj:]
tail=' destruct(invoke p(exec p fuel)"pool_alloc0"[locals s 1]s)'
assert before[before.index(tail,i):]==after[after.index(tail,ai):]
assert before[i:before.index(tail,i)]=='Proof.\n intros Lookup Run;cbn[poolCopy0Body step evalArgs evalE bind]in Run.\n'
expected='''Proof.
 intros Lookup Run.
 change(bind
   (bind(invoke p(exec p fuel)"pool_alloc0"[locals s 1]s)
    (fun callResult=>let '(values,mid):=callResult in
     Ok(Normal,setLocs mid[2%nat]values)))
   (fun outcome=>let '(outSignal,after):=outcome in
    match outSignal with
    | Normal=>step p(exec p fuel)(Seq copy0Loop(Return[Var 2]))after
    | _=>Ok(outSignal,after)
    end)=Ok(signal,t))in Run.
'''
assert after[ai:after.index(tail,ai)]==expected
semantics=read(R/'rocq/AguaL.v','80bf5a235dfc8ea1c4373488aaea995595132286814bfb2a4bc04478ec1f47a4').decode()
assert '| Seq a b=>r <- step p k a s ;;'in semantics and '| Call xs f args=>vs <- evalArgs args s ;; r <- invoke p k f vs s ;;'in semantics
loop=read(R/'rocq/AguaLArenaPoolCopy0Loop.v','9b8dff6f7dbe6b9d83e973e67414a9d0deb6283a9e2d33b5416796b52c20daa6').decode();assert 'Seq(Call[2%nat]"pool_alloc0"[Var 1])(Seq copy0Loop(Return[Var 2]))'in loop
read(R/'rocq/AguaLArenaPoolCopy0.v','31b28fa5d3ce18ed663188c376c601727b74afc568075b0997d8c0092a0dc280')
peer=doc(a.peer_path,a.peer_sha256);assert peer['source_review_passed']is True and peer['blocking_findings']==[] and peer['proof_acceptance']is peer['full_port_complete']is False
if 'checked_files'in peer:
 for p,d in peer['checked_files'].items():read(p,d)
read(Path(__file__).resolve())
record={'schema':'pool_copy0_body_controlled_reduction_root_source_review_v1','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'checked_files':dict(sorted(checked.items())),'candidate':ref(H/'after/AguaLArenaPoolCopy0.v'),'preserved_before':ref(H/'before/AguaLArenaPoolCopy0.v'),'independent_source_review':ref(a.peer_path),'source_review_passed':True,'blocking_findings':[],'only_initial_tactic_of_pool_copy0_body_success_changed':True,'all_statements_definitions_imports_and_other_proofs_unchanged':True,'nested_seq_call_binds_match_source_definitions':True,'exact_timeout_tactic_observed':False,'runtime_improvement_demonstrated':False,'canonical_source_modified':False,'failed_generation_modified':False,'compiler_executed':False,'kernel_audit_performed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
out=H/'root-source-review.json';b=(json.dumps(record,indent=2,sort_keys=True)+'\n').encode();out.open('xb').write(b);print(json.dumps({'root_review':{'path':str(out),'sha256':hashlib.sha256(b).hexdigest()},'checked_files':len(checked),'source_review_passed':True,'compiler_executed':False,'full_port_complete':False}))
