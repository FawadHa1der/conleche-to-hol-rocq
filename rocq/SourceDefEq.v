(** Definitional equality on the source's annotated free-variable syntax.
    Binder congruence opens both bodies with the second domain, exactly as
    CoreDefEq does. Context and leaf grading are reconstructed for that call. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SetTheory Syntax Denotes Semantics Kernel LevelCompare
  BlockInstall BlockPositivity MajorPreparation OpenSyntaxFacts OpenTyping
  SourceFrame SourceContext SourceClaims SourceReduction.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDefEq.
Import BlockInstallation BlockPositivity MajorPreparation OpenSyntaxFacts OpenTyping SourceFrame SourceContext.
Section Equality.
Context {V : Type} `{ST : SetTheory V}.
Variable (env : Env) (m : EnvModel env) (phi : Name -> nat).
Let cv := em_cval m.
Theorem refl : forall d a, SourceClaims.DefEq env m phi d a a.
Proof. intros d a gamma rho hfa hfb hca hcb hs hga hgb hwa hwb hna hnb; reflexivity. Qed.
Theorem symm : forall d a b, SourceClaims.DefEq env m phi d a b -> SourceClaims.DefEq env m phi d b a.
Proof. intros d a b h gamma rho hfb hfa hcb hca hs hgb hga hwb hwa hnb hna; symmetry; eapply h; eauto. Qed.
Theorem redL : forall d a a' b,
  SourceClaims.Red env m phi d a a' -> SourceClaims.DefEq env m phi d a' b ->
  SourceClaims.DefEq env m phi d a b.
Proof.
  intros d a a' b hr he gamma rho hfa hfb hca hcb hs hga hgb hwa hwb hna hnb.
  destruct (hr hfa) as [hfa' [hsub hsem]].
  destruct (hsem gamma rho hca hs hga hwa hna) as [hwa' ha].
  pose proof (ctx_sub cv env phi d gamma a a' hsub hca) as hca'.
  pose proof (leaves_gr_sub cv env phi d a a' rho hsub hga) as hga'.
  rewrite ha; apply (he gamma rho hfa' hfb hca' hcb hs hga' hgb hwa' hwb); congruence.
Qed.
Theorem redR : forall d a b b',
  SourceClaims.Red env m phi d b b' -> SourceClaims.DefEq env m phi d a b' ->
  SourceClaims.DefEq env m phi d a b.
Proof. intros d a b b' hr he; apply symm; apply redL with (a':=b'); [exact hr|apply symm; exact he]. Qed.
Theorem sort : forall d u v, UniverseCompare.isEquiv u v=Some true ->
  SourceClaims.DefEq env m phi d (ESort u) (ESort v).
Proof.
  intros d u v he gamma rho hfa hfb hca hcb hs hga hgb hwa hwb hna hnb.
  cbn [readAt closeN interp]; f_equal; apply UniverseCompare.isEquiv_sound; exact he.
Qed.
Theorem constant : forall d c us vs, UniverseCompare.isEquivList us vs=Some true ->
  SourceClaims.DefEq env m phi d (EConst c us) (EConst c vs).
Proof.
  intros d c us vs he gamma rho hfa hfb hca hcb hs hga hgb hwa hwb hna hnb.
  apply (@DefEq_const_sound V ST env m phi gamma c us vs); try assumption.
  apply UniverseCompare.acceptEquivList_true; exact he.
Qed.
Theorem fvar : forall d i A B, SourceClaims.DefEq env m phi d (EFVar i A) (EFVar i B).
Proof. intros d i A B gamma rho hfa hfb hca hcb hs hga hgb hwa hwb hna hnb; reflexivity. Qed.
Theorem application : forall d f1 a1 f2 a2,
  SourceClaims.DefEq env m phi d f1 f2 -> SourceClaims.DefEq env m phi d a1 a2 ->
  SourceClaims.DefEq env m phi d (EApp f1 a1) (EApp f2 a2).
Proof.
  intros d f1 a1 f2 a2 hf ha gamma rho hfr1 hfr2 hc1 hc2 hs hg1 hg2 hw1 hw2 hn1 hn2.
  destruct (proj1 (SourceReduction.frame_app d f1 a1) hfr1) as [hff1 hfa1].
  destruct (proj1 (SourceReduction.frame_app d f2 a2) hfr2) as [hff2 hfa2].
  destruct (proj1 (ctx_app cv env phi d gamma f1 a1) hc1) as [hcf1 hca1].
  destruct (proj1 (ctx_app cv env phi d gamma f2 a2) hc2) as [hcf2 hca2].
  assert (hgf1 : LeavesGr cv env phi d f1 rho) by (intros i ty hi; apply (hg1 i ty); apply in_app_iff; auto).
  assert (hga1 : LeavesGr cv env phi d a1 rho) by (intros i ty hi; apply (hg1 i ty); apply in_app_iff; auto).
  assert (hgf2 : LeavesGr cv env phi d f2 rho) by (intros i ty hi; apply (hg2 i ty); apply in_app_iff; auto).
  assert (hga2 : LeavesGr cv env phi d a2 rho) by (intros i ty hi; apply (hg2 i ty); apply in_app_iff; auto).
  destruct (@app_slot V ST env m phi (readAt d f1) (readAt d a1) rho hw1 hn1) as [A1 [B1 [hslot1 [hm1 ht1]]]].
  destruct (@app_slot V ST env m phi (readAt d f2) (readAt d a2) rho hw2 hn2) as [A2 [B2 [hslot2 [hm2 ht2]]]].
  destruct hw1 as [hwf1 [hwa1 _]]; destruct hw2 as [hwf2 [hwa2 _]].
  pose proof (hf gamma rho hff1 hff2 hcf1 hcf2 hs hgf1 hgf2 hwf1 hwf2 (@fn_ne_pt V ST env m phi (readAt d f1) (readAt d a1) rho hn1) (@fn_ne_pt V ST env m phi (readAt d f2) (readAt d a2) rho hn2)) as hef.
  rewrite <-hef in hslot2; pose proof (piSet_dom_unique hslot1 hslot2) as heA; rewrite <-heA in hm2.
  assert (hea : interp cv env phi rho (readAt d a1)=interp cv env phi rho (readAt d a2)).
  { apply (IsTy_eq_of_ne_pt ht1 hm1 hm2); exact (ha gamma rho hfa1 hfa2 hca1 hca2 hs hga1 hga2 hwa1 hwa2). }
  change (app (interp cv env phi rho (readAt d f1)) (interp cv env phi rho (readAt d a1))=
    app (interp cv env phi rho (readAt d f2)) (interp cv env phi rho (readAt d a2))).
  fold cv in hef; rewrite hef,hea; reflexivity.
Qed.
Theorem pi : forall d A1 B1 A2 B2,
  SourceClaims.DefEq env m phi d A1 A2 ->
  SourceClaims.DefEq env m phi (S d) (instantiate1 B1 (EFVar d A2) 0) (instantiate1 B2 (EFVar d A2) 0) ->
  SourceClaims.DefEq env m phi d (EForall A1 B1) (EForall A2 B2).
Proof.
  intros d A1 B1 A2 B2 ha hb gamma rho hf1 hf2 hc1 hc2 hs hg1 hg2 hw1 hw2 hn1 hn2.
  destruct (proj1 (SourceReduction.frame_pi d A1 B1) hf1) as [hfA1 [hwsB1 [hbbB1 hlB1]]].
  destruct (proj1 (SourceReduction.frame_pi d A2 B2) hf2) as [hfA2 [hwsB2 [hbbB2 hlB2]]].
  destruct (proj1 (ctx_pi cv env phi d gamma A1 B1) hc1) as [hcA1 hcB1].
  destruct (proj1 (ctx_pi cv env phi d gamma A2 B2) hc2) as [hcA2 hcB2].
  assert (hgA1 : LeavesGr cv env phi d A1 rho) by (intros i ty hi; apply (hg1 i ty); apply in_app_iff; auto).
  assert (hgB1 : LeavesGr cv env phi d B1 rho) by (intros i ty hi; apply (hg1 i ty); apply in_app_iff; auto).
  assert (hgA2 : LeavesGr cv env phi d A2 rho) by (intros i ty hi; apply (hg2 i ty); apply in_app_iff; auto).
  assert (hgB2 : LeavesGr cv env phi d B2 rho) by (intros i ty hi; apply (hg2 i ty); apply in_app_iff; auto).
  destruct hw1 as [hwA1 [htA1 [hwB1 htB1]]]; destruct hw2 as [hwA2 [htA2 [hwB2 htB2]]].
  pose proof (ha gamma rho hfA1 hfA2 hcA1 hcA2 hs hgA1 hgA2 hwA1 hwA2 (IsTy_ne_pt htA1) (IsTy_ne_pt htA2)) as heA.
  assert (hop1 : readAt (S d) (instantiate1 B1 (EFVar d A2) 0)=closeN d 1 B1).
  { unfold readAt; apply closeN_open_binder; [apply wscoped_range; exact hwsB1|exact hbbB1]. }
  assert (hop2 : readAt (S d) (instantiate1 B2 (EFVar d A2) 0)=closeN d 1 B2).
  { unfold readAt; apply closeN_open_binder; [apply wscoped_range; exact hwsB2|exact hbbB2]. }
  change (piV (interp cv env phi rho (readAt d A1)) (fun x=>interp cv env phi (push x rho) (closeN d 1 B1))=
    piV (interp cv env phi rho (readAt d A2)) (fun x=>interp cv env phi (push x rho) (closeN d 1 B2))).
  fold cv in heA; rewrite heA; apply piV_congr; intros x hx.
  assert (hx1 : x ∈ˢ interp cv env phi rho (readAt d A1)) by (rewrite heA; exact hx).
  assert (hs' : Sat cv env phi (readAt d A2::gamma) (push x rho)).
  { apply (proj2 (@Sat_cons V ST cv env phi (readAt d A2) gamma x rho)); auto. }
  rewrite <-hop1,<-hop2; apply (hb (readAt d A2::gamma) (push x rho)).
  - apply frame_open; assumption.
  - apply frame_open; assumption.
  - apply ctx_open; assumption.
  - apply ctx_open; assumption.
  - exact hs'.
  - apply (leaves_gr_open cv env phi d gamma A2 B1 rho x); try assumption; split; assumption.
  - apply (leaves_gr_open cv env phi d gamma A2 B2 rho x); try assumption; split; assumption.
  - rewrite hop1; exact (hwB1 x hx1).
  - rewrite hop2; exact (hwB2 x hx).
  - rewrite hop1; exact (IsTy_ne_pt (htB1 x hx1)).
  - rewrite hop2; exact (IsTy_ne_pt (htB2 x hx)).
Qed.
End Equality.
End SourceDefEq.
Print Assumptions SourceDefEq.application.
Print Assumptions SourceDefEq.pi.
