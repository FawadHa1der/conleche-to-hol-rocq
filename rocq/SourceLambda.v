(** Lambda telescope equality is unconditional: its innermost body has full
    inferred types, while outer layers preserve equality even at the proof
    point. This is stronger than the ordinary conditional DefEq claim. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import SetTheory Syntax SyntaxEquality Denotes Semantics Kernel
  BlockInstall BlockPositivity MajorPreparation OpenSyntaxFacts OpenTyping
  SourceFrame SourceContext SourceClaims SourceReduction SourceDefEq CoreLiterals CoreReduction CoreDefEq.
Import ListNotations.
Unset Implicit Arguments.
Module SourceLambda.
Import CoreLiterals BlockInstallation BlockPositivity MajorPreparation OpenSyntaxFacts OpenTyping SourceFrame SourceContext.
Section Lambda.
Context {V : Type} `{ST : SetTheory V}.
Variable (env : Env) (m : EnvModel env) (phi : Name -> nat).
Let cv := em_cval m.
Definition Equal d a b := forall gamma rho,
  Frame d a -> Frame d b -> CtxOkS cv env phi d gamma a -> CtxOkS cv env phi d gamma b ->
  Sat cv env phi gamma rho -> LeavesGr cv env phi d a rho -> LeavesGr cv env phi d b rho ->
  WellDenoted cv env phi rho (readAt d a) -> WellDenoted cv env phi rho (readAt d b) ->
  interp cv env phi rho (readAt d a)=interp cv env phi rho (readAt d b).
Lemma equal_defeq : forall d a b, Equal d a b -> SourceClaims.DefEq env m phi d a b.
Proof. intros d a b h gamma rho hfa hfb hca hcb hs hga hgb hwa hwb hna hnb; eapply h; eauto. Qed.
Lemma equal_refl : forall d a, Equal d a a.
Proof. intros d a gamma rho hfa hfb hca hcb hs hga hgb hwa hwb; reflexivity. Qed.
Theorem typed_equal : forall d a b ta tb,
  SourceClaims.Full env m phi d a ta -> SourceClaims.Full env m phi d b tb ->
  SourceClaims.DefEq env m phi d a b -> SourceClaims.DefEq env m phi d ta tb -> Equal d a b.
Proof.
  intros d a b ta tb hia hib he ht gamma rho hfa hfb hca hcb hs hga hgb hwa hwb.
  destruct (hia hfa) as [hfta [hsubta hsema]]; destruct (hib hfb) as [hftb [hsubtb hsemb]].
  destruct (hsema gamma rho hca hs hga) as [_ [[hwta htta] hma]].
  destruct (hsemb gamma rho hcb hs hgb) as [_ [[hwtb httb] hmb]].
  pose proof (ctx_sub cv env phi d gamma a ta hsubta hca) as hcta.
  pose proof (ctx_sub cv env phi d gamma b tb hsubtb hcb) as hctb.
  pose proof (leaves_gr_sub cv env phi d a ta rho hsubta hga) as hgta.
  pose proof (leaves_gr_sub cv env phi d b tb rho hsubtb hgb) as hgtb.
  pose proof (ht gamma rho hfta hftb hcta hctb hs hgta hgtb hwta hwtb (IsTy_ne_pt htta) (IsTy_ne_pt httb)) as het.
  rewrite het in hma; apply (IsTy_eq_of_ne_pt httb hma hmb).
  exact (he gamma rho hfa hfb hca hcb hs hga hgb hwa hwb).
Qed.
Theorem lambda : forall d A1 b1 A2 b2,
  SourceClaims.DefEq env m phi d A1 A2 ->
  Equal (S d) (instantiate1 b1 (EFVar d A2) 0) (instantiate1 b2 (EFVar d A2) 0) ->
  Equal d (ELam A1 b1) (ELam A2 b2).
Proof.
  intros d A1 b1 A2 b2 ha hb gamma rho hf1 hf2 hc1 hc2 hs hg1 hg2 hw1 hw2.
  destruct (proj1 (SourceReduction.frame_lam d A1 b1) hf1) as [hfA1 [hwsb1 [hbbb1 hlb1]]].
  destruct (proj1 (SourceReduction.frame_lam d A2 b2) hf2) as [hfA2 [hwsb2 [hbbb2 hlb2]]].
  destruct (proj1 (ctx_lam cv env phi d gamma A1 b1) hc1) as [hcA1 hcb1].
  destruct (proj1 (ctx_lam cv env phi d gamma A2 b2) hc2) as [hcA2 hcb2].
  assert (hgA1 : LeavesGr cv env phi d A1 rho) by (intros i ty hi; apply (hg1 i ty); apply in_app_iff; auto).
  assert (hgb1 : LeavesGr cv env phi d b1 rho) by (intros i ty hi; apply (hg1 i ty); apply in_app_iff; auto).
  assert (hgA2 : LeavesGr cv env phi d A2 rho) by (intros i ty hi; apply (hg2 i ty); apply in_app_iff; auto).
  assert (hgb2 : LeavesGr cv env phi d b2 rho) by (intros i ty hi; apply (hg2 i ty); apply in_app_iff; auto).
  destruct hw1 as [hwA1 [htA1 [hwb1 _]]]; destruct hw2 as [hwA2 [htA2 [hwb2 _]]].
  pose proof (ha gamma rho hfA1 hfA2 hcA1 hcA2 hs hgA1 hgA2 hwA1 hwA2 (IsTy_ne_pt htA1) (IsTy_ne_pt htA2)) as heA.
  assert (hop1 : readAt (S d) (instantiate1 b1 (EFVar d A2) 0)=closeN d 1 b1).
  { unfold readAt; apply closeN_open_binder; [apply wscoped_range; exact hwsb1|exact hbbb1]. }
  assert (hop2 : readAt (S d) (instantiate1 b2 (EFVar d A2) 0)=closeN d 1 b2).
  { unfold readAt; apply closeN_open_binder; [apply wscoped_range; exact hwsb2|exact hbbb2]. }
  change (lamV (interp cv env phi rho (readAt d A1)) (fun x=>interp cv env phi (push x rho) (closeN d 1 b1))=
    lamV (interp cv env phi rho (readAt d A2)) (fun x=>interp cv env phi (push x rho) (closeN d 1 b2))).
  fold cv in heA; rewrite heA; apply lamV_congr; intros x hx.
  assert (hx1 : x ∈ˢ interp cv env phi rho (readAt d A1)) by (rewrite heA; exact hx).
  assert (hs' : Sat cv env phi (readAt d A2::gamma) (push x rho)).
  { apply (proj2 (@Sat_cons V ST cv env phi (readAt d A2) gamma x rho)); auto. }
  rewrite <-hop1,<-hop2; apply (hb (readAt d A2::gamma) (push x rho)).
  - apply frame_open; assumption.
  - apply frame_open; assumption.
  - apply ctx_open; assumption.
  - apply ctx_open; assumption.
  - exact hs'.
  - apply (leaves_gr_open cv env phi d gamma A2 b1 rho x); try assumption; split; assumption.
  - apply (leaves_gr_open cv env phi d gamma A2 b2 rho x); try assumption; split; assumption.
  - rewrite hop1; exact (hwb1 x hx1).
  - rewrite hop2; exact (hwb2 x hx).
Qed.
Variable (r : CoreReduction.Calls).
Hypothesis defeq_calls : forall d a b, CoreReduction.defeq r env d a b=ret true -> SourceClaims.DefEq env m phi d a b.
Hypothesis infer_calls : forall d a T, CoreReduction.infer r env d a=ret T -> SourceClaims.Full env m phi d a T.
Theorem inner : forall mode d b1 b2,
  verifiedChecks mode=true -> CoreDefEq.defeqLamsInner mode r env d b1 b2=ret true -> Equal (S d) b1 b2.
Proof.
  intros mode d b1 b2 hm h; unfold CoreDefEq.defeqLamsInner in h.
  destruct (CoreReduction.defeq r env (S d) b1 b2) as [err|ok] eqn:he; cbn [bind ret] in h; try discriminate.
  destruct ok; try discriminate; rewrite hm in h.
  destruct (CoreReduction.infer r env (S d) b1) as [err1|t1] eqn:hi1; cbn [bind ret] in h; try discriminate.
  destruct (CoreReduction.infer r env (S d) b2) as [err2|t2] eqn:hi2; cbn [bind ret] in h; try discriminate.
  apply typed_equal with (ta:=t1) (tb:=t2); [apply infer_calls|apply infer_calls|apply defeq_calls|apply defeq_calls]; assumption.
Qed.
Theorem telescope : forall fuel mode d A1 b1 A2 b2,
  verifiedChecks mode=true -> CoreDefEq.defeqLams mode r env fuel d A1 b1 A2 b2=ret true ->
  Equal d (ELam A1 b1) (ELam A2 b2).
Proof.
  induction fuel as [|fuel ih]; intros mode d A1 b1 A2 b2 hm h;
    cbn [CoreDefEq.defeqLams] in h;
    destruct (CoreReduction.defeq r env d A1 A2) as [err|ok] eqn:he;
    cbn [bind ret] in h; try discriminate; destruct ok; try discriminate;
    apply lambda; [apply defeq_calls; exact he| |apply defeq_calls; exact he|].
  - eapply inner; eauto.
  - remember (instantiate1 b1 (EFVar d A2) 0) as ob1.
    remember (instantiate1 b2 (EFVar d A2) 0) as ob2.
    destruct ob1; try solve [eapply inner; eauto].
    destruct ob2; try solve [eapply inner; eauto].
    destruct (eqExpr (ELam ob1_1 ob1_2) (ELam ob2_1 ob2_2)) eqn:hsyn.
    + apply eqExpr_true in hsyn; inversion hsyn; subst; apply equal_refl.
    + eapply ih; eauto.
Qed.
End Lambda.
End SourceLambda.
Print Assumptions SourceLambda.telescope.
