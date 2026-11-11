(** The generated index list removes only the callee parameter prefix.
    At every surviving position, the exact read-back argument agrees
    with the source leaf argument under the call substitution. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  RestoredTelescopeSyntax RestoredRecursivePath CallSubstitutionSyntax CallOpenedTelescope.
Import ListNotations.
Unset Implicit Arguments.
Module CallIndexSplit.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck RestoredTelescopeSyntax CallSubstitutionSyntax.
Lemma args_range:forall e d,fvarRange e<=d->forall a,In a(getAppArgs e)->fvarRange a<=d.
Proof.
  induction e;intros d bound a inside;cbn[getAppArgs]in inside;try contradiction.
  apply in_app_iff in inside as[inside|inside].
  - apply(IHe1 d);[cbn[fvarRange]in bound;lia|exact inside].
  - destruct inside as[<-|[]];cbn[fvarRange]in bound;lia.
Qed.
Lemma indexed:forall A B(f:A->B)xs ys np j x y,
  map f(skipn np xs)=map f(skipn np ys)->np<=j->nth_error xs j=Some x->nth_error ys j=Some y->f x=f y.
Proof.
  intros A B f xs ys np j x y same low left right.
  pose proof(f_equal(fun zs=>nth_error zs(j-np))same)as item;cbn beta in item.
  rewrite !nth_error_map,!nth_error_skipn in item;replace(np+(j-np))with j in item by lia.
  rewrite left,right in item;injection item;trivial.
Qed.
Theorem argument:forall ctx prog fvs i D ds leaf,
  i<=length fvs->fvarRange leaf<=hiAt ctx(length prog)+i+length ds->
  let f:=imagesAfter(nestHoleImg ctx prog)(hiAt ctx(length prog))(firstn i fvs)in
  let vs:=RestoredRecursivePath.restoredVars f(hiAt ctx(length prog)+i)D ds in
  let image:=imagesAfter f(hiAt ctx(length prog)+i)vs in
  forall pre target np,
  map eraseFVarTys(skipn np(pre++map(replaceFVars image)(getAppArgs leaf)))=
    map eraseFVarTys(skipn np target)->
  forall j a w,np<=length pre+j->nth_error(getAppArgs leaf)j=Some a->
    nth_error target(length pre+j)=Some w->
    ErasedEq w(substFvars(hiAt ctx(length prog)+i)D(callSubst ctx prog fvs)a).
Proof.
  intros ctx prog fvs i D ds leaf count scope f vs image pre target np equal j a w after left right.
  assert(readback:nth_error(pre++map(replaceFVars image)(getAppArgs leaf))(length pre+j)=Some(replaceFVars image a)).
  { rewrite nth_error_app2 by lia;replace(length pre+j-length pre)with j by lia;rewrite nth_error_map,left;reflexivity. }
  pose proof(indexed Expr Expr eraseFVarTys _ _ _ _ _ _ equal after readback right)as tied.
  eapply erased_trans;[symmetry;exact tied|apply CallOpenedTelescope.leaf;[exact count|]].
  eapply args_range;[exact scope|eapply nth_error_In;exact left].
Qed.
Theorem skip_prefix:forall A(pre xs:list A)np,length pre<=np->
  skipn np(pre++xs)=skipn(np-length pre)xs.
Proof. intros;rewrite skipn_app,skipn_all2 by assumption;reflexivity. Qed.
Theorem boundary:forall A(pre xs:list A),skipn(length pre)(pre++xs)=xs.
Proof. intros;rewrite skip_prefix by lia;rewrite Nat.sub_diag;reflexivity. Qed.
End CallIndexSplit.
Print Assumptions CallIndexSplit.argument.
