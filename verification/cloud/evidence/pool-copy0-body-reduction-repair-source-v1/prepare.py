"""Preserve the timed-out source and prepare one uncompiled proof-body edit."""
import difflib, hashlib, json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');H=R/'verification/cloud/evidence/pool-copy0-body-reduction-repair-source-v1'
P=R/'rocq/AguaLArenaPoolCopy0.v';EXPECTED='31b28fa5d3ce18ed663188c376c601727b74afc568075b0997d8c0092a0dc280'
before=P.read_bytes();assert hashlib.sha256(before).hexdigest()==EXPECTED
old=' intros Lookup Run;cbn[poolCopy0Body step evalArgs evalE bind]in Run.\n'
new=''' intros Lookup Run.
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
source=before.decode();assert source.count(old)==1
after=source.replace(old,new).encode()
prefix,tail=source.split('Proof.\n',1);first,rest=tail.split('Qed.\n',1)
new_prefix,new_tail=after.decode().split('Proof.\n',1);new_first,new_rest=new_tail.split('Qed.\n',1)
checks={
 'original_canonical_pin_exact':hashlib.sha256(before).hexdigest()==EXPECTED,
 'theorem_statement_imports_module_context_unchanged':prefix==new_prefix,
 'all_bytes_after_first_Qed_unchanged':rest==new_rest,
 'exactly_one_original_tactic_span_replaced':source.count(old)==1 and first.replace(old,new)==new_first,
 'body_remainder_after_call_exposure_unchanged':first.split(old,1)[1]==new_first.split(new,1)[1],
 'call_result_bind_preserved':'(bind(invoke p(exec p fuel)"pool_alloc0"[locals s 1]s)'in new,
 'outer_Seq_bind_preserved':new.startswith(' intros Lookup Run.\n change(bind\n   (bind'),
 'tail_retained_as_step_Seq':'| Normal=>step p(exec p fuel)(Seq copy0Loop(Return[Var 2]))after'in new,
 'nonnormal_signal_preserved':'| _=>Ok(outSignal,after)'in new,
 'allocator_destruct_precedes_reduction':new_first.split(new,1)[1].startswith(' destruct(invoke p(exec p fuel)"pool_alloc0"[locals s 1]s)\n   as[[values mid]|error]eqn:Call;cbn[bind]in Run;'),
 'no_new_assumption_or_admission':not any(x in new for x in ['Admitted','admit','Axiom','Parameter','Hypothesis','assume']),
 'no_definition_or_transparency_change':not any(x in new for x in ['Definition','Fixpoint','Opaque','Transparent','Strategy']),
}
agual=(R/'rocq/AguaL.v').read_text();loop=(R/'rocq/AguaLArenaPoolCopy0Loop.v').read_text()
checks['exact_Seq_equation_inspected']='| Seq a b=>r <- step p k a s ;; let \'(r,t):=r in match r with Normal=>step p k b t | _=>Ok (r,t) end'in agual
checks['exact_Call_equation_inspected']='| Call xs f args=>vs <- evalArgs args s ;; r <- invoke p k f vs s ;; let \'(rs,t):=r in Ok (Normal,setLocs t xs rs)'in agual
checks['exact_body_definition_inspected']='Seq(Call[2%nat]"pool_alloc0"[Var 1])(Seq copy0Loop(Return[Var 2])).'in loop
assert all(checks.values()),checks
for directory in ('before','after'):(H/directory).mkdir(exist_ok=False)
for name,raw in [('before/AguaLArenaPoolCopy0.v',before),('after/AguaLArenaPoolCopy0.v',after)]:
    with (H/name).open('xb')as f:f.write(raw)
diff=''.join(difflib.unified_diff(source.splitlines(True),after.decode().splitlines(True),fromfile='before/AguaLArenaPoolCopy0.v',tofile='after/AguaLArenaPoolCopy0.v'))
with (H/'candidate.diff').open('x')as f:f.write(diff)
def save(name,value):
    raw=(json.dumps(value,indent=2,sort_keys=True)+'\n').encode()
    with (H/name).open('xb')as f:f.write(raw)
    return {'path':str(H/name),'sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw)}
before_ref={'path':str(H/'before/AguaLArenaPoolCopy0.v'),'sha256':EXPECTED,'bytes':len(before)}
after_ref={'path':str(H/'after/AguaLArenaPoolCopy0.v'),'sha256':hashlib.sha256(after).hexdigest(),'bytes':len(after)}
report=save('source-checks.json',{'schema':'pool_copy0_body_controlled_reduction_source_checks_v1','checks':checks,'check_count':len(checks),'all_passed':True,'before':before_ref,'candidate':after_ref,
 'canonical_source_modified':False,'failed_build_read_or_modified':False,'compiler_executed':False,'kernel_audit_executed':False,'candidate_proof_checked':False,'proof_acceptance':False,'full_port_complete':False})
diagnosis=save('diagnosis.json',{'schema':'pool_copy0_body_controlled_reduction_diagnosis_v1','before':before_ref,'candidate':after_ref,
 'actual_failure_reported_by_root':{'session_id':73700,'terminal_chunk':'b0f3c5','outer_exit_code':1,'module':'AguaLArenaPoolCopy0','module_index':690,'last_compiled_module':689,'supervisor_wall_seconds':300.103984,'worker_exit_code':-15,'peak_rss_bytes':888356864,'minimum_headroom_bytes':28788727808,'kernel_audit_reached':False},
 'exact_stalled_tactic_observed':False,
 'source_identified_reduction_boundary':'The first proof starts by reducing poolCopy0Body, recursive step, evalArgs, evalE and bind across the complete body, before the allocator invoke is destructed. The tail contains the embedded copy loop. This is the broadest explicit reduction at that boundary; the timeout receipt alone does not locate the stalled tactic.',
 'candidate_strategy':'Replace that reduction with the exact nested bind shape of outer Seq and Call. Keep the tail as step over Seq(copy0Loop,Return). The existing allocator destruct then resolves the Call bind before any later conversion exposes the tail.',
 'conversion_argument':['Unfold poolCopy0Body into Seq(Call[2] pool_alloc0 [Var1],Seq(copy0Loop,Return[Var2])).','Unfold step only at the outer Seq and Call.','evalArgs[Var1] s reduces to Ok[locals s 1].','Retain the Call bind around invoke and the outer Seq bind; do not reassociate binds.','The outer Normal continuation is exactly step of the remaining Seq, and nonnormal signals pass through unchanged.'],
 'unchanged_scope':'Both theorem statements, imports, module context, all definitions, and every proof byte after the replaced initial tactic are unchanged.',
 'limits':'Source checks do not prove convertibility, compilation success, runtime improvement, or absence of a later hotspot. Candidate remains uncompiled and canonical source remains unchanged.',
 'canonical_source_modified':False,'compiler_executed':False,'proof_acceptance':False,'full_port_complete':False})
assert P.read_bytes()==before
print(json.dumps({'before':before_ref,'candidate':after_ref,'source_checks':report,'diagnosis':diagnosis,'checks':len(checks),'canonical_unchanged':True,'compiler_executed':False},indent=2))
