(** The actual apply_rec guards: malformed/meta cases and the distinguished
    long-number abort, before any arena mutation or helper call. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontApplyRecCode.
Import ListNotations X64Words AguaL AguaLFrontApplyRecCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontApplyRecGuards.
Local Opaque U W word byte invoke applyRecTail.
Lemma apply_rec_zero p k strName numName levelName s : U(locals s 0)=0 ->
 step p k(applyRecBody strName numName levelName)s=Error(Aborted(W 0)).
Proof.
 intro Zero;unfold applyRecBody;cbn[step evalC evalE evalCmp bind];unfold X64Words.eqb;cbn[bind].
 change(U(W 0))with 0;rewrite Zero,Z.eqb_refl;reflexivity.
Qed.
Lemma apply_rec_meta p k strName numName levelName s : U(locals s 0)=7 ->
 step p k(applyRecBody strName numName levelName)s=Ok(Returned[W 0],s).
Proof.
 intro Meta;unfold applyRecBody;cbn[step evalC evalE evalCmp bind];unfold X64Words.eqb;cbn[bind].
 change(U(W 0))with 0;change(U(W 7))with 7;rewrite Meta;cbn[Z.eqb Pos.eqb bind];rewrite Meta;reflexivity.
Qed.
Lemma apply_rec_long p k strName numName levelName s :
 U(locals s 0)<>0 -> U(locals s 0)<>7 ->
 (locals s 1=applyRecNone \/ locals s 2=applyRecNone) ->
 step p k(applyRecBody strName numName levelName)s=Error(Aborted applyRecLong).
Proof.
 intros Nonzero Nonmeta Long;unfold applyRecBody;cbn[step evalC evalE evalCmp bind];unfold X64Words.eqb;cbn[bind].
 change(U(W 0))with 0;change(U(W 7))with 7.
 rewrite(proj2(Z.eqb_neq _ _)Nonzero);cbn[step bind].
 rewrite(proj2(Z.eqb_neq _ _)Nonmeta);cbn[step bind].
 destruct Long as[Long|Long];rewrite Long,Z.eqb_refl;[reflexivity|].
 destruct(U(locals s 1)=?U applyRecNone);reflexivity.
Qed.
Local Transparent applyRecTail.
Lemma apply_rec_long_c p k strName numName levelName s :
 (U(locals s 0)=2 \/ U(locals s 0)=4 \/ U(locals s 0)=5) ->
 locals s 3=applyRecNone ->
 step p k(applyRecBody strName numName levelName)s=Error(Aborted applyRecLong).
Proof.
 intros Kind Long;unfold applyRecBody,applyRecTail.
 cbn[step evalC evalE evalCmp bind];unfold X64Words.eqb;cbn[bind].
 change(U(W 0))with 0;change(U(W 7))with 7;change(U(W 1))with 1;
 change(U(W 2))with 2;change(U(W 4))with 4;change(U(W 5))with 5.
 destruct Kind as[Kind|[Kind|Kind]];
 repeat (rewrite Kind;cbn[Z.eqb Pos.eqb bind]);
 destruct(U(locals s 1)=?U applyRecNone), (U(locals s 2)=?U applyRecNone);cbn[bind];
 try reflexivity;repeat (rewrite Kind;cbn[Z.eqb Pos.eqb bind]);rewrite Long,Z.eqb_refl;reflexivity.
Qed.
Local Transparent invoke.
Theorem apply_rec_long_invoke p fuel name strName numName levelName s pl idx a c d :
 lookup p name=Some(exactApplyRec strName numName levelName) ->
 U pl<>0 ->U pl<>7 ->(idx=applyRecNone \/ a=applyRecNone) ->
 invoke p(exec p(Datatypes.S fuel))name[pl;idx;a;c;d]s=Error(Aborted applyRecLong).
Proof.
 intros Lookup Nonzero Nonmeta Long;unfold invoke;rewrite Lookup;cbn[exactApplyRec body exec].
 rewrite apply_rec_long;[reflexivity|exact Nonzero|exact Nonmeta|exact Long].
Qed.
Theorem apply_rec_long_c_invoke p fuel name strName numName levelName s pl idx a c d :
 lookup p name=Some(exactApplyRec strName numName levelName) ->
 (U pl=2 \/ U pl=4 \/ U pl=5) ->c=applyRecNone ->
 invoke p(exec p(Datatypes.S fuel))name[pl;idx;a;c;d]s=Error(Aborted applyRecLong).
Proof.
 intros Lookup Kind Long;unfold invoke;rewrite Lookup;cbn[exactApplyRec body exec].
 rewrite apply_rec_long_c;[reflexivity|exact Kind|exact Long].
Qed.
Print Assumptions apply_rec_long_invoke.
Print Assumptions apply_rec_long_c_invoke.
End AguaLFrontApplyRecGuards.
