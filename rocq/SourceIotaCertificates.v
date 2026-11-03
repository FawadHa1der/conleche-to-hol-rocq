(** The actual iotaCertsFull loop yields argument membership in every
    instantiated domain, including proof-valued domains. Contexts and
    well-denoted residual telescopes are derived along the executed spine. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall BlockPositivity
  MajorPreparation OpenSyntaxFacts OpenTyping SourceFrame SourceContext SourceClaims SourceReduction
  SourceCheckedTerm IotaExecution.
Import ListNotations.
Unset Implicit Arguments.
Module SourceIotaCertificates.
Import BlockInstallation BlockPositivity MajorPreparation OpenSyntaxFacts OpenTyping SourceFrame SourceContext.
Section Certificates.
Context {V : Type} `{ST : SetTheory V}.
Variable (env : Env) (m : EnvModel env) (phi : Name->nat).
Let cv := em_cval m.
Variable (d : nat) (gamma : list Expr) (rho : nat->V).
Definition Good e := Frame d e /\ CtxOkS cv env phi d gamma e /\ LeavesGr cv env phi d e rho.
Lemma good_app : forall f a, Good (EApp f a) <-> Good f /\ Good a.
Proof.
  intros f a; unfold Good; rewrite SourceReduction.frame_app,ctx_app; split.
  - intros [[hff hfa] [[hcf hca] hg]]; split.
    + split; [exact hff|split; [exact hcf|]].
      intros i ty hi; apply (hg i ty); apply in_app_iff; auto.
    + split; [exact hfa|split; [exact hca|]].
      intros i ty hi; apply (hg i ty); apply in_app_iff; auto.
  - intros [[hff [hcf hgf]] [hfa [hca hga]]]; split; [auto|split; [auto|]].
    intros i ty hi; apply in_app_iff in hi; destruct hi as [hi|hi].
    + exact (hgf i ty hi).
    + exact (hga i ty hi).
Qed.
Lemma good_domain : forall A B, Good (EForall A B) -> Good A.
Proof.
  intros A B [hf [hc hg]]; split.
  - exact (proj1 (proj1 (SourceReduction.frame_pi d A B) hf)).
  - split; [exact (proj1 (proj1 (ctx_pi cv env phi d gamma A B) hc))|].
    intros i ty hi; apply (hg i ty); apply in_app_iff; auto.
Qed.
Lemma good_instantiate : forall A B a, Good (EForall A B) -> Good a -> Good (instantiate1 B a 0).
Proof.
  intros A B a [hf [hc hg]] [hfa [hca hga]].
  destruct (proj1 (SourceReduction.frame_pi d A B) hf) as [hfA [hwB [hbB hlB]]].
  destruct (proj1 (ctx_pi cv env phi d gamma A B) hc) as [hcA hcB].
  split; [apply frame_instantiate; assumption|split].
  - split; [exact (proj1 hca)|intros i ty hi].
    destruct (instantiate_leaves B a 0 (i,ty) hi) as [hiB|hia].
    + exact (proj2 hcB i ty hiB).
    + exact (proj2 hca i ty hia).
  - intros i ty hi; destruct (instantiate_leaves B a 0 (i,ty) hi) as [hiB|hia].
    + apply (hg i ty); apply in_app_iff; auto.
    + exact (hga i ty hia).
Qed.
Lemma residual_reading : forall A B a, Good (EForall A B) -> Good a ->
  readAt d (instantiate1 B a 0)=inst0 (closeN d 1 B) (readAt d a).
Proof.
  intros A B a [hf _] [hfa _]; destruct (proj1 (SourceReduction.frame_pi d A B) hf) as [_ [hwB [hbB _]]].
  unfold readAt,inst0; apply closeN_instantiate1; [apply wscoped_range; exact hwB|exact hbB|exact (proj1 (proj2 hfa))].
Qed.
Inductive Fit : Expr -> list Expr -> Prop :=
  | fit_nil : forall T, Fit T []
  | fit_cons : forall A B a args,
      WellDenoted cv env phi rho (readAt d a) ->
      interp cv env phi rho (readAt d a) ∈ˢ interp cv env phi rho (readAt d A) ->
      Fit (instantiate1 B a 0) args -> Fit (EForall A B) (a::args).
Variable ops : CheckerOps.
Hypothesis infer_calls : forall e T, opInfer ops env d e=ret T -> SourceClaims.Full env m phi d e T.
Hypothesis defeq_calls : forall a b, opDefEq ops env d a b=ret true -> SourceClaims.DefEq env m phi d a b.
Hypothesis sat : Sat cv env phi gamma rho.
Theorem certified : forall args T,
  IotaExecution.CertifiedSpine ops env d T args ->
  Good T -> Forall Good args -> WellDenoted cv env phi rho (readAt d T) -> Fit T args.
Proof.
  intros args T h; induction h as [T|A B a args ta hi he hrest ih]; intros hgood hargs hw.
  - constructor.
  - inversion hargs as [|? ? hga hgas]; subst.
    pose proof (good_domain A B hgood) as hgA.
    pose proof hw as hwpi; change (WellDenoted cv env phi rho (EForall (readAt d A) (closeN d 1 B))) in hwpi.
    cbn [WellDenoted] in hwpi; destruct hwpi as [hwA [hTA [hwB hTB]]].
    destruct hga as [hfa [hca hla]], hgA as [hfA [hcA hlA]].
    destruct (SourceCheckedTerm.claims env m phi d a ta A (infer_calls a ta hi) (defeq_calls ta A he)
      hfa hfA gamma rho hca hcA sat hla hlA (conj hwA hTA)) as [hwa hma].
    constructor; [exact hwa|exact hma|].
    apply ih; [apply good_instantiate with (A:=A); [exact hgood|exact (conj hfa (conj hca hla))]|exact hgas|].
    rewrite (residual_reading A B a hgood (conj hfa (conj hca hla))).
    apply (proj2 (@WellDenoted_inst0 V ST cv env phi (closeN d 1 B) (readAt d a) rho hwa)); exact (hwB _ hma).
Qed.
Theorem run : forall T args,
  IotaExecution.iotaCertsFull ops env d T args=ret true ->
  Good T -> Forall Good args -> WellDenoted cv env phi rho (readAt d T) -> Fit T args.
Proof. intros T args h; apply certified; exact (IotaExecution.iotaCertsFull_success ops env d args T h). Qed.
Theorem arguments : forall T args, Fit T args -> Forall (fun a=>WellDenoted cv env phi rho (readAt d a)) args.
Proof. intros T args h; induction h; constructor; assumption. Qed.
End Certificates.
End SourceIotaCertificates.
Print Assumptions SourceIotaCertificates.run.
