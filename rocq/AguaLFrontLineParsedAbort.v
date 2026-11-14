(** Actual post-line_rec sequence, including successful real skip_ws and
    its proven complete state preservation before a propagated abort. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLFrontApplyRecCode AguaLFrontSkipCode AguaLFrontSkipExecution
 AguaLFrontLineCode AguaLFrontLineEndAbort.
Import ListNotations X64Words AguaL AguaLFrontApplyRecCode AguaLFrontSkipCode AguaLFrontSkipExecution
 AguaLFrontLineCode AguaLFrontLineEndAbort.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontLineParsedAbort.
Local Opaque U W word byte invoke skipValue.
Theorem front_line_parsed_long p fuel skipName declName recName exprName strName numName levelName s values after :
 lookup p skipName=Some(exactSkip whitespaceClasses) ->
 lookup p recName=Some(exactApplyRec strName numName levelName) ->
 U(locals s 9)<>0 ->0<U(locals s 4)<7 ->(locals s 5=applyRecNone \/ locals s 6=applyRecNone) ->
 invoke p(exec p(Datatypes.S fuel))skipName[locals s 9]s=Ok(values,after) ->
 LineEndGood(heap s)(skipValue(heap s)whitespaceClasses(locals s 9)) ->
 step p(exec p(Datatypes.S fuel))(frontLineAfterRecord skipName declName recName exprName)s=Error(Aborted applyRecLong).
Proof.
 intros Skip Lookup Nonzero Kind Long Call End.
 destruct(skip_invoke p(Datatypes.S fuel)whitespaceClasses skipName s(locals s 9)values after Skip Call)as[Values Same].
 subst values after;unfold frontLineAfterRecord;cbn[step evalC evalE evalCmp bind];unfold X64Words.eqb.
 change(U(W 0))with 0;rewrite(proj2(Z.eqb_neq _ _)Nonzero);cbn[bind step evalArgs evalE].
 rewrite Call;cbn[bind setLocs hd tl].
 apply(front_line_end_long p fuel declName recName exprName strName numName levelName);
 cbn[setLoc heap locals Nat.eqb];assumption.
Qed.
Print Assumptions front_line_parsed_long.
End AguaLFrontLineParsedAbort.
