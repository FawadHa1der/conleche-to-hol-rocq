(** Actual newline/end handling, preserving the selected application's
    real error or result. No successful application is postulated. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontLineCode AguaLFrontLineApplyRun.
Import ListNotations X64Words AguaL AguaLFrontLineCode AguaLFrontLineApplyRun.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontLineEndRun.
Definition frontLineEndRun p k declName recName exprName s :=
 if U(locals s 10)<?U(len8(heap s)243) then
 b<-ld8(heap s)243(locals s 10);;
 if U b=?10 then frontLineFinishRun p k declName recName exprName(setLoc s 2(add(locals s 10)(W 1)))
 else Ok(Returned[W 0;W 0],s)
 else frontLineFinishRun p k declName recName exprName(setLoc s 2(W 0)).
Local Opaque word byte U W ld8 len8 frontLineFinishRun.
Theorem front_line_end_run p k declName recName exprName s:
 step p k(frontLineEnd declName recName exprName)s=frontLineEndRun p k declName recName exprName s.
Proof.
 unfold frontLineEnd,frontLineEndRun;cbn[step evalC evalE evalCmp bind].
 destruct(U(locals s 10)<?U(len8(heap s)243))eqn:Inside;cbn[bind].
 - apply Z.ltb_lt in Inside;destruct(ld8(heap s)243(locals s 10))as[b|error];cbn[bind];[|reflexivity].
   unfold X64Words.eqb;change(U(W 10))with 10;destruct(U b=?10);cbn[bind step evalE];[apply front_line_finish_run|].
   cbn[step evalC evalE evalCmp bind];rewrite(proj2(Z.leb_gt _ _)Inside);reflexivity.
 - apply Z.ltb_ge in Inside;cbn[step evalC evalE evalCmp bind].
   rewrite(proj2(Z.leb_le _ _)Inside);cbn[step evalE bind];apply front_line_finish_run.
Qed.
End AguaLFrontLineEndRun.
Print Assumptions AguaLFrontLineEndRun.front_line_end_run.
