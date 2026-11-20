(** Full actual apply_expr equation: every freshness, constructor and write
    call is real, with exact failures and heap effects retained. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLCallReframe AguaLFrontApplyExprCode AguaLFrontApplyExprNodeRun.
Import ListNotations X64Words AguaL AguaLStage AguaLCallReframe AguaLFrontApplyExprCode AguaLFrontApplyExprNodeRun.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontApplyExprRun.
Definition exprApplyRun p k freshName nodeName putName tag index a b c s:=
 r<-invoke p k freshName[index]s;;let '(_,after):=r in exprApplyNodeRun p k nodeName putName tag index a b c after.
Local Opaque word byte U W invoke exec exprApplyNodeRun.
Theorem expr_apply_body_restore p k freshName nodeName putName s ls tag index a b c:
 ls 0%nat=tag->ls 1%nat=index->ls 2%nat=a->ls 3%nat=b->ls 4%nat=c->
 (r<-step p k(applyExprBody freshName nodeName putName)(State(heap s)ls);;
 let '(signal,after):=r in Ok(retVal signal,State(heap after)(locals s)))=
 exprApplyRun p k freshName nodeName putName tag index a b c s.
Proof.
 intros Tag Index A B C.
 assert(Reframe:exprApplyRun p k freshName nodeName putName tag index a b c s=
 (r<-invoke p k freshName[index](State(heap s)ls);;let '(_,after):=r in
 exprApplyNodeRun p k nodeName putName tag index a b c(State(heap after)(locals s)))).
 { unfold exprApplyRun;rewrite(call_heap_continuation (list word*state) p k freshName[index]s ls
   (fun values m=>exprApplyNodeRun p k nodeName putName tag index a b c(State m(locals s)))).
   symmetry;exact(call_restored_bind (list word*state) p k freshName[index]s
   (fun values after=>exprApplyNodeRun p k nodeName putName tag index a b c after)). }
 rewrite Reframe;unfold applyExprBody;cbn[step evalArgs evalE bind locals];rewrite Index.
 destruct(invoke p k freshName[index](State(heap s)ls))as[[values after]|error]eqn:Call;cbn[bind];[|reflexivity].
 pose proof(@invoke_locals p k freshName[index](State(heap s)ls)values after Call)as Locals.
 apply(expr_apply_node_restore p k nodeName putName(State(heap after)(locals s))(locals(setLocs after[5%nat]values))tag index a b c);
 cbn[setLocs setLoc locals Nat.eqb];rewrite Locals;assumption.
Qed.
Theorem expr_apply_run p fuel name freshName nodeName putName s tag index a b c:
 lookup p name=Some(exactApplyExpr freshName nodeName putName)->
 invoke p(exec p(Datatypes.S fuel))name[tag;index;a;b;c]s=
 exprApplyRun p(exec p fuel)freshName nodeName putName tag index a b c s.
Proof.
 intro Lookup;unfold invoke at 1;rewrite Lookup.
 change((r<-step p(exec p fuel)(applyExprBody freshName nodeName putName)(State(heap s)(localsInit[tag;index;a;b;c]));;
 let '(signal,after):=r in Ok(retVal signal,State(heap after)(locals s)))=
 exprApplyRun p(exec p fuel)freshName nodeName putName tag index a b c s).
 apply expr_apply_body_restore;reflexivity.
Qed.
End AguaLFrontApplyExprRun.
Print Assumptions AguaLFrontApplyExprRun.expr_apply_run.
