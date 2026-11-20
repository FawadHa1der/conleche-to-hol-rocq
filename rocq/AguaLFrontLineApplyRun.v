(** Exact front_line application dispatch. The selected application is the
    real interpreter call, including its errors and heap effects. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLFrontLineCode.
Import ListNotations X64Words AguaL AguaLStage AguaLFrontLineCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontLineApplyRun.
Definition frontLineCall p k declName recName exprName s :=
 if U(locals s 4)=?0 then invoke p k declName[add(locals s 3)(W 1)]s else
 if U(locals s 4)<=?7 then invoke p k recName[locals s 4;locals s 5;locals s 6;locals s 7;locals s 8]s else
 invoke p k exprName[locals s 4;locals s 5;locals s 6;locals s 7;locals s 8]s.
Definition frontLineFinishRun p k declName recName exprName s :=
 r<-frontLineCall p k declName recName exprName s;;
 let '(values,after):=r in Ok(Returned[W 1;locals s 2],setLocs after[1%nat]values).
Local Opaque word byte U W invoke.
Lemma front_line_call_locals p k declName recName exprName s values after:
 frontLineCall p k declName recName exprName s=Ok(values,after)->locals after=locals s.
Proof.
 unfold frontLineCall;destruct(U(locals s 4)=?0);[|destruct(U(locals s 4)<=?7)];apply invoke_locals.
Qed.
Theorem front_line_finish_run p k declName recName exprName s:
 step p k(frontLineFinish declName recName exprName)s=frontLineFinishRun p k declName recName exprName s.
Proof.
 unfold frontLineFinish,frontLineApply,frontLineFinishRun.
 cbn[step evalC evalE evalCmp evalArgs bind X64CompilerBin.X64CompilerBin.evalBin];unfold X64Words.eqb.
 change(U(W 0))with 0;change(U(W 7))with 7.
 unfold frontLineCall;destruct(U(locals s 4)=?0);[|destruct(U(locals s 4)<=?7)];cbn[bind].
 all:match goal with |-context[invoke ?p ?k ?name ?args ?st]=>
 destruct(invoke p k name args st)as[[values after]|error]eqn:Call end.
 all:cbn[bind step evalArgs evalE setLocs setLoc locals Nat.eqb];try reflexivity.
 all:apply invoke_locals in Call;rewrite Call;reflexivity.
Qed.
End AguaLFrontLineApplyRun.
Print Assumptions AguaLFrontLineApplyRun.front_line_finish_run.
