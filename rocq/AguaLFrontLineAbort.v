(** A real selected apply_rec abort propagates through front_line unchanged.
    No handler turns a long-number abort into the malformed-line return pair. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontApplyRecCode AguaLFrontApplyRecGuards AguaLFrontLineCode.
Import ListNotations X64Words AguaL AguaLFrontApplyRecCode AguaLFrontApplyRecGuards AguaLFrontLineCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontLineAbort.
Local Opaque U W word byte invoke.
Theorem front_line_finish_long p fuel declName recName exprName strName numName levelName s :
 lookup p recName=Some(exactApplyRec strName numName levelName) ->
 0<U(locals s 4)<7 ->(locals s 5=applyRecNone \/ locals s 6=applyRecNone) ->
 step p(exec p(Datatypes.S fuel))(frontLineFinish declName recName exprName)s=Error(Aborted applyRecLong).
Proof.
 intros Lookup Kind Long;unfold frontLineFinish,frontLineApply.
 cbn[step evalC evalE evalCmp evalArgs bind];unfold X64Words.eqb.
 change(U(W 0))with 0;change(U(W 7))with 7.
 rewrite(proj2(Z.eqb_neq (U(locals s 4)) 0)ltac:(lia));cbn[bind].
 rewrite(proj2(Z.leb_le (U(locals s 4)) 7)ltac:(lia));cbn[bind].
 rewrite(apply_rec_long_invoke p fuel recName strName numName levelName s
   (locals s 4)(locals s 5)(locals s 6)(locals s 7)(locals s 8)Lookup ltac:(lia)ltac:(lia)Long);reflexivity.
Qed.
Theorem front_line_finish_long_c p fuel declName recName exprName strName numName levelName s :
 lookup p recName=Some(exactApplyRec strName numName levelName) ->
 (U(locals s 4)=2 \/ U(locals s 4)=4 \/ U(locals s 4)=5) ->locals s 7=applyRecNone ->
 step p(exec p(Datatypes.S fuel))(frontLineFinish declName recName exprName)s=Error(Aborted applyRecLong).
Proof.
 intros Lookup Kind Long;unfold frontLineFinish,frontLineApply.
 cbn[step evalC evalE evalCmp evalArgs bind];unfold X64Words.eqb.
 change(U(W 0))with 0;change(U(W 7))with 7.
 rewrite(proj2(Z.eqb_neq (U(locals s 4)) 0)ltac:(intuition lia));cbn[bind].
 rewrite(proj2(Z.leb_le (U(locals s 4)) 7)ltac:(intuition lia));cbn[bind].
 rewrite(apply_rec_long_c_invoke p fuel recName strName numName levelName s
   (locals s 4)(locals s 5)(locals s 6)(locals s 7)(locals s 8)Lookup Kind Long);reflexivity.
Qed.
Print Assumptions front_line_finish_long.
End AguaLFrontLineAbort.
