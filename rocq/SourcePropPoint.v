(** Proof-point elimination at the infer-only grade. The Pi case uses the
    opened body's point property, so hereditary values are handled without
    assuming that an infer-only type holds its subject. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall
  BlockPositivity MajorPreparation OpenSyntaxFacts OpenTyping SourceFrame SourceContext
  IOGrade SourceClaims SourceIOPi SourceReduction.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePropPoint.
Import BlockInstallation BlockPositivity MajorPreparation OpenSyntaxFacts OpenTyping SourceFrame SourceContext.
Section ProofPoints.
Context {V : Type} `{ST : SetTheory V}.
Variable (env : Env) (m : EnvModel env) (phi : Name -> nat).
Let cv := em_cval m.
Definition PropPoint d T := Frame d T -> forall gamma rho value,
  CtxOkS cv env phi d gamma T -> Sat cv env phi gamma rho -> LeavesGr cv env phi d T rho ->
  IOGrade.OpenIORel cv env phi d T rho value -> value=pt.
Lemma member_point : forall d T tt u gamma rho value,
  SourceClaims.IO env m phi d T tt -> SourceClaims.Red env m phi d tt (ESort u) ->
  (forall A B, tt=EForall A B -> ESort u=tt) -> Level_eval phi u=0 ->
  Frame d T -> CtxOkS cv env phi d gamma T -> Sat cv env phi gamma rho -> LeavesGr cv env phi d T rho ->
  IOGrade.IOMem cv env phi (readAt d T) rho value -> value=pt.
Proof.
  intros d T tt u gamma rho value hi hr rigid hu hf hc hs hg [hw [hT hm]].
  pose proof (SourceIOPi.type_in_sort env m phi d T tt u gamma rho hi hr rigid hf hc hs hg (conj hw hT)) as hmem.
  rewrite hu in hmem; exact (eq_pt_of_mem_univ_zero hmem hm).
Qed.
Theorem non_pi : forall d T tt u,
  (forall A B, T<>EForall A B) ->
  SourceClaims.IO env m phi d T tt -> SourceClaims.Red env m phi d tt (ESort u) ->
  (forall A B, tt=EForall A B -> ESort u=tt) -> Level_eval phi u=0 ->
  PropPoint d T.
Proof.
  intros d T tt u hnp hi hr rigid hu hf gamma rho value hc hs hg [hp|[hm|hh]].
  - exact hp.
  - eapply member_point; eauto.
  - destruct (@IOGrade.hered_shape V ST cv env phi (readAt d T) rho value hh) as [A [B he]].
    destruct T; cbn [readAt closeN] in he; try discriminate.
    exfalso; apply (hnp T1 T2); reflexivity.
Qed.
Theorem pi : forall d A B tt u,
  SourceClaims.IO env m phi d (EForall A B) tt -> SourceClaims.Red env m phi d tt (ESort u) ->
  (forall X Y, tt=EForall X Y -> ESort u=tt) -> Level_eval phi u=0 ->
  PropPoint (S d) (instantiate1 B (EFVar d A) 0) -> PropPoint d (EForall A B).
Proof.
  intros d A B tt u hi hr rigid hu hpbody hf gamma rho value hc hs hg [hp|[hm|hh]].
  - exact hp.
  - eapply member_point; eauto.
  - destruct (proj1 (SourceReduction.frame_pi d A B) hf) as [hfA [hwB [hbB hlB]]].
    destruct (proj1 (ctx_pi cv env phi d gamma A B) hc) as [hcA hcB].
    assert (hsubA : LeavesSub A (EForall A B)) by (intros l h; apply in_app_iff; auto).
    assert (hsubB : LeavesSub B (EForall A B)) by (intros l h; apply in_app_iff; auto).
    pose proof (leaves_gr_sub cv env phi d (EForall A B) A rho hsubA hg) as hgA.
    pose proof (leaves_gr_sub cv env phi d (EForall A B) B rho hsubB hg) as hgB.
    pose proof (ctx_open cv env phi d gamma A B hcA hcB hfA hlB) as hcop.
    pose proof (frame_open d A B hfA hwB hbB hlB) as hfop.
    change (IOGrade.IOHered cv env phi (EForall (readAt d A) (closeN d 1 B)) rho value) in hh.
    destruct hh as [hwA [hTA [hgraph [[x [hx hne]] hbody]]]].
    assert (hopen : readAt (S d) (instantiate1 B (EFVar d A) 0)=closeN d 1 B).
    { unfold readAt; apply closeN_open_binder; [apply wscoped_range; exact hwB|exact hbB]. }
    exfalso; apply hne; apply (hpbody hfop (readAt d A::gamma) (push x rho) (app value x) hcop).
    + apply (proj2 (@Sat_cons V ST cv env phi (readAt d A) gamma x rho)); auto.
    + apply (leaves_gr_open cv env phi d gamma A B rho x hcA hcB hfA hlB hgA hgB); split; assumption.
    + unfold IOGrade.OpenIORel; rewrite hopen; exact (hbody x hx).
Qed.
Theorem proof_irrelevance : forall d a ta b,
  SourceClaims.IO env m phi d a ta -> PropPoint d ta ->
  SourceClaims.DefEq env m phi d a b.
Proof.
  intros d a ta b hi hp gamma rho hfa hfb hca hcb hs hga hgb hwa hwb hna hnb.
  destruct (hi hfa) as [hft [hsub hsem]].
  pose proof (ctx_sub cv env phi d gamma a ta hsub hca) as hct.
  pose proof (leaves_gr_sub cv env phi d a ta rho hsub hga) as hgt.
  exfalso; apply hna; exact (hp hft gamma rho _ hct hs hgt (proj1 (hsem gamma rho hca hs hga hwa))).
Qed.
End ProofPoints.
End SourcePropPoint.
Print Assumptions SourcePropPoint.pi.
Print Assumptions SourcePropPoint.proof_irrelevance.
