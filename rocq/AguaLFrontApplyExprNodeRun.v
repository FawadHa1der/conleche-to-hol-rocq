(** Actual node construction feeds its returned handle to the actual ID
    writer. Caller locals used for the stream index are proved restored. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLCallReframe AguaLFrontApplyExprCode AguaLFrontApplyExprFinish.
Import ListNotations X64Words AguaL AguaLStage AguaLCallReframe AguaLFrontApplyExprCode AguaLFrontApplyExprFinish.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontApplyExprNodeRun.
Definition exprApplyNodeRun p k nodeName putName tag index a b c s:=
 r<-invoke p k nodeName[tag;a;b;c]s;;let '(values,after):=r in
 exprApplyFinishRun p k putName index(hd(W 0)values)after.
Local Opaque word byte U W invoke exprApplyFinishRun.
Theorem expr_apply_node_restore p k nodeName putName s ls tag index a b c:
 ls 0%nat=tag->ls 1%nat=index->ls 2%nat=a->ls 3%nat=b->ls 4%nat=c->
 (r<-step p k(applyExprNode nodeName putName)(State(heap s)ls);;
 let '(signal,after):=r in Ok(retVal signal,State(heap after)(locals s)))=
 exprApplyNodeRun p k nodeName putName tag index a b c s.
Proof.
 intros Tag Index A B C.
 assert(Reframe:exprApplyNodeRun p k nodeName putName tag index a b c s=
 (r<-invoke p k nodeName[tag;a;b;c](State(heap s)ls);;let '(values,after):=r in
 exprApplyFinishRun p k putName index(hd(W 0)values)(State(heap after)(locals s)))).
 { unfold exprApplyNodeRun;rewrite(call_heap_continuation (list word*state) p k nodeName[tag;a;b;c]s ls
   (fun values m=>exprApplyFinishRun p k putName index(hd(W 0)values)(State m(locals s)))).
   symmetry;exact(call_restored_bind (list word*state) p k nodeName[tag;a;b;c]s
   (fun values after=>exprApplyFinishRun p k putName index(hd(W 0)values)after)). }
 rewrite Reframe;unfold applyExprNode;cbn[step evalArgs evalE bind locals];rewrite Tag,A,B,C.
 destruct(invoke p k nodeName[tag;a;b;c](State(heap s)ls))as[[values after]|error]eqn:Call;cbn[bind];[|reflexivity].
 pose proof(@invoke_locals p k nodeName[tag;a;b;c](State(heap s)ls)values after Call)as Locals.
 apply(expr_apply_finish_restore p k putName(State(heap after)(locals s))(locals(setLocs after[6%nat]values))index(hd(W 0)values));
 cbn[setLocs setLoc locals Nat.eqb];[rewrite Locals;exact Index|reflexivity].
Qed.
End AguaLFrontApplyExprNodeRun.
Print Assumptions AguaLFrontApplyExprNodeRun.expr_apply_node_restore.
