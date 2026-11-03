(** Accepted constructor return-index guards yield actual index-reading
    agreement at every two candidate tuple frames under the same fields. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockPositivity OpenTyping FlatPosMono HoleMono TupleTower HoleFrame FlatTeleAcc.
Import ListNotations.
Unset Implicit Arguments.
Module ConstructorReturnReading.
Module HM := HoleMonotonicity.
Module HF := MemberHoleFrames.
Module FT := FlatTelescopeAccessibility.
Import BlockPositivity OpenTyping FlatPositivityMono.
Lemma consList_low : forall V(xs : list V)rho rho' i,i<length xs -> HM.consList xs rho i=HM.consList xs rho' i.
Proof.
  intros V xs;induction xs as[|x xs ih];intros rho rho' i hi;simpl in hi|-*;[lia|].
  destruct(Nat.lt_ge_cases i(length xs))as[hl|hl];[apply ih;exact hl|].
  assert(he : i=length xs)by lia;subst i;clear ih hi hl;revert rho rho';induction xs as[|y xs ih];intros rho rho';simpl;[reflexivity|].
  assert(hhigh : forall zs(r : nat->V)j,length zs<=j -> HM.consList zs r j=r(j-length zs)).
  { clear;induction zs as[|a zs hz];intros r j hj;simpl in hj|-*;[f_equal;lia|].
    rewrite hz by lia;unfold push;destruct(j-length zs)eqn:he;[lia|f_equal;lia]. }
  rewrite !hhigh by lia;replace(S(length xs)-length xs)with 1 by lia;reflexivity.
Qed.
Lemma consList_high : forall V(xs : list V)rho i,length xs<=i -> HM.consList xs rho i=rho(i-length xs).
Proof.
  intros V xs;induction xs as[|x xs ih];intros rho i hi;simpl;[f_equal;lia|].
  rewrite ih by(simpl in hi;lia);unfold push;destruct(i-length xs)eqn:he;[simpl in hi;lia|f_equal;simpl in hi;lia].
Qed.
Lemma spineFit_length : forall V(ST : SetTheory V)cval env phi fs rho xs,
  @HM.SpineFit V ST cval env phi rho fs xs -> length xs=length fs.
Proof.
  intros V ST cval env phi fs;induction fs;intros rho[|x xs]hf;simpl in *;try contradiction;[reflexivity|f_equal;exact(IHfs(push x rho)xs(proj2 hf))].
Qed.
Section Derived.
Context {V : Type}(C : P.Ops V)(M : P.Meta V)(H : P.Laws C).
Let ST : SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval : Name->(Name->nat)->V)(env : Env)(phi : Name->nat).
Theorem return_index_agree : forall np k n rest,
  Scoped(np+k+n)rest ->
  forallb(fun e=>negb(nestOcc[](np)(np+k)e))(getAppArgs rest)=true ->
  forall rho rho',(forall i,k<=i ->rho i=rho' i) -> forall xs,length xs=n ->
  forall e,In e(getAppArgs rest) ->
  interp cval env phi(HM.consList xs rho)(readAt(np+k+n)e)=
  interp cval env phi(HM.consList xs rho')(readAt(np+k+n)e).
Proof.
  intros np k n rest hs hg rho rho' hr xs hlen e he.
  pose proof(appArgs_scoped rest(np+k+n)hs)as hargs;rewrite Forall_forall in hargs;destruct(hargs e he)as[hf hb].
  apply forallb_forall with(x:=e)in hg;[apply negb_true_iff in hg|exact he].
  apply(HM.interp_noBVar cval env phi _ (HM.closedHoles(np+k+n)np(np+k))).
  - apply HM.readAt_noBVar with(names:=[]);assumption.
  - intros i hi;destruct(Nat.lt_ge_cases i(length xs))as[hl|hl].
    + apply consList_low;exact hl.
    + rewrite !consList_high by exact hl;apply hr.
      destruct(Nat.le_gt_cases k(i-length xs));[assumption|exfalso;apply hi;unfold HM.closedHoles;lia].
Qed.
Lemma nestOcc_names_erase : forall e names lo hi,nestOcc names lo hi e=false -> nestOcc[]lo hi e=false.
Proof.
  induction e;intros names lo hi he;simpl in *;try exact he;try reflexivity.
  - apply orb_false_iff in he as[ha hb];rewrite(IHe1 names lo hi ha),(IHe2 names lo hi hb);reflexivity.
  - apply orb_false_iff in he as[ha hb];rewrite(IHe1 names lo hi ha),(IHe2 names lo hi hb);reflexivity.
  - apply orb_false_iff in he as[ha hb];rewrite(IHe1 names lo hi ha),(IHe2 names lo hi hb);reflexivity.
  - apply orb_false_iff in he as[hab hc];apply orb_false_iff in hab as[ha hb];rewrite(IHe1 names lo hi ha),(IHe2 names lo hi hb),(IHe3 names lo hi hc);reflexivity.
  - eapply IHe;exact he.
Qed.
Theorem return_guard_agree : forall ctx n rest,
  Scoped(hiAt ctx 0+n)rest ->
  forallb(fun e=>negb(nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx 0)e))(getAppArgs rest)=true ->
  forall u ids params x y xs,length xs=n -> forall e,In e(getAppArgs rest) ->
  interp cval env phi(HM.consList xs(HF.frame C M H cval env phi(length(ctxNames ctx))u ids params x))(readAt(hiAt ctx 0+n)e)=
  interp cval env phi(HM.consList xs(HF.frame C M H cval env phi(length(ctxNames ctx))u ids params y))(readAt(hiAt ctx 0+n)e).
Proof.
  intros ctx n rest hs hg u ids params x y xs hlen e he;unfold hiAt in *;rewrite Nat.add_0_r in *.
  eapply return_index_agree;[exact hs| | |exact hlen|exact he].
  - apply forallb_forall;intros a ha;apply negb_true_iff;eapply nestOcc_names_erase.
    apply forallb_forall with(x:=a)in hg;[apply negb_true_iff in hg;exact hg|exact ha].
  - intros i hi;rewrite !HF.frame_param by exact hi;reflexivity.
Qed.
End Derived.
End ConstructorReturnReading.
Print Assumptions ConstructorReturnReading.return_guard_agree.
