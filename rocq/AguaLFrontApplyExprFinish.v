(** Exact successful or failed expression handle check and actual table
    insertion, including restoration of the original caller's locals. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontApplyExprCode.
Import ListNotations X64Words AguaL AguaLFrontApplyExprCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontApplyExprFinish.
Definition exprPutResult(r:result(list word*state)):=match r with
 |Error e=>Error e|Ok(_,after)=>Ok([W 0],after)end.
Definition exprApplyFinishRun p k putName index value s:=
 if U(W 4294967296)<=?U value then Error(Aborted(W 0))else exprPutResult(invoke p k putName[index;value]s).
Lemma expr_put_restore p k putName args s ls:
 (r<-invoke p k putName args(State(heap s)ls);;
 let '(values,after):=r in Ok([W 0],State(heap after)(locals s)))=exprPutResult(invoke p k putName args s).
Proof.
 unfold invoke,exprPutResult;cbn[heap];destruct(lookup p putName)as[fd|];[|reflexivity].
 destruct(k(body fd)(State(heap s)(localsInit args)))as[[signal after]|error];reflexivity.
Qed.
Local Opaque word byte U W invoke.
Theorem expr_apply_finish_restore p k putName s ls index value:
 ls 1%nat=index->ls 6%nat=value->
 (r<-step p k(applyExprFinish putName)(State(heap s)ls);;
 let '(signal,after):=r in Ok(retVal signal,State(heap after)(locals s)))=
 exprApplyFinishRun p k putName index value s.
Proof.
 intros Index Value;unfold applyExprFinish,exprApplyFinishRun;cbn[step evalC evalE evalCmp evalArgs bind locals].
 rewrite Value;destruct(U(W 4294967296)<=?U value);cbn[step evalE evalArgs bind locals];[reflexivity|].
 rewrite Index,Value.
 rewrite <-expr_put_restore with(ls:=ls).
 destruct(invoke p k putName[index;value](State(heap s)ls))as[[values after]|error];
 cbn[bind step evalArgs evalE retVal setLocs setLoc heap];reflexivity.
Qed.
End AguaLFrontApplyExprFinish.
Print Assumptions AguaLFrontApplyExprFinish.expr_apply_finish_restore.
