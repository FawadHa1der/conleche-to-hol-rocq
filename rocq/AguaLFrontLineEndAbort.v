(** A syntactically closed line reaches the actual record application;
    its long-number abort is preserved through the newline/end check. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontApplyRecCode AguaLFrontLineCode AguaLFrontLineAbort.
Import ListNotations X64Words AguaL AguaLFrontApplyRecCode AguaLFrontLineCode AguaLFrontLineAbort.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontLineEndAbort.
Definition LineEndGood m q := U(len8 m 243)<=U q \/
 (U q<U(len8 m 243) /\ ld8 m 243 q=Ok(W 10)).
Local Opaque U W word byte invoke ld8 len8.
Theorem front_line_end_long p fuel declName recName exprName strName numName levelName s :
 lookup p recName=Some(exactApplyRec strName numName levelName) ->
 0<U(locals s 4)<7 ->(locals s 5=applyRecNone \/ locals s 6=applyRecNone) ->
 LineEndGood(heap s)(locals s 10) ->
 step p(exec p(Datatypes.S fuel))(frontLineEnd declName recName exprName)s=Error(Aborted applyRecLong).
Proof.
 intros Lookup Kind Long End;unfold frontLineEnd;cbn[step evalC evalE evalCmp bind].
 unfold LineEndGood in End;destruct End as[Outside|[Inside Read]].
 - rewrite(proj2(Z.ltb_ge _ _)Outside);cbn[bind step evalC evalE evalCmp].
   rewrite(proj2(Z.leb_le _ _)Outside);cbn[bind step evalE].
   apply(front_line_finish_long p fuel declName recName exprName strName numName levelName);
   cbn[setLoc locals Nat.eqb];assumption.
 - rewrite(proj2(Z.ltb_lt _ _)Inside);cbn[bind];rewrite Read;cbn[bind].
   unfold X64Words.eqb;rewrite Z.eqb_refl;cbn[bind step evalE].
   apply(front_line_finish_long p fuel declName recName exprName strName numName levelName);
   cbn[setLoc locals Nat.eqb];assumption.
Qed.
Print Assumptions front_line_end_long.
End AguaLFrontLineEndAbort.
