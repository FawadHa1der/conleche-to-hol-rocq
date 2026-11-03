(** Kernel derivations transport along an extension preserving constant lookup.
    Used to check closed pinned signatures once, then interpret them in any
    modeled environment containing their dependencies. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics Kernel Frontend.
Import ListNotations.
Definition EnvIncludes (small large : Env) := forall c ci,
  Env_find small c = Some ci -> Env_find large c = Some ci.
Lemma EnvIncludes_of_members : forall small large,
  (forall ci, In ci (env_consts small) -> Env_find large (ci_name ci) = Some ci) ->
  EnvIncludes small large.
Proof.
  intros small large hm c ci hf; destruct (@Env_find_In small c ci hf) as [hi hn].
  rewrite <- hn; exact (hm ci hi).
Qed.
Lemma natLit_wf_mono : forall small large, EnvIncludes small large ->
  natLit_wf small -> natLit_wf large.
Proof.
  intros small large hi [ci0 [ci1 [h0 [hl0 [h1 hl1]]]]].
  exists ci0,ci1; repeat split; eauto.
Qed.
Lemma strLit_wf_mono : forall small large, EnvIncludes small large ->
  strLit_wf small -> strLit_wf large.
Proof.
  intros small large hi [hn [cn [cc [ct [co [cs hs]]]]]].
  split; [eapply natLit_wf_mono; eauto|].
  exists cn,cc,ct,co,cs; intuition eauto.
Qed.
Theorem kernel_env_mono : forall small large, EnvIncludes small large ->
  (forall G e e', Red small G e e' -> Red large G e e') /\
  (forall G a b, DefEq small G a b -> DefEq large G a b) /\
  (forall G T a b, DefEqIn small G T a b -> DefEqIn large G T a b) /\
  (forall G e T, Infer small G e T -> Infer large G e T).
Proof.
  intros small large hi; apply Kernel_mutind; intros.
  - eapply Red_refl; eauto using natLit_wf_mono, strLit_wf_mono.
  - eapply Red_trans; eauto using natLit_wf_mono, strLit_wf_mono.
  - eapply Red_appFn; eauto using natLit_wf_mono, strLit_wf_mono.
  - eapply Red_beta; eauto using natLit_wf_mono, strLit_wf_mono.
  - eapply Red_zeta; eauto using natLit_wf_mono, strLit_wf_mono.
  - eapply Red_delta; eauto using natLit_wf_mono, strLit_wf_mono.
  - eapply Red_natLit; eauto using natLit_wf_mono, strLit_wf_mono.
  - eapply Red_strLit; eauto using natLit_wf_mono, strLit_wf_mono.
  - eapply DefEq_refl; eauto using natLit_wf_mono, strLit_wf_mono.
  - eapply DefEq_symm; eauto using natLit_wf_mono, strLit_wf_mono.
  - eapply DefEq_redL; eauto using natLit_wf_mono, strLit_wf_mono.
  - eapply DefEq_sort; eauto using natLit_wf_mono, strLit_wf_mono.
  - eapply DefEq_const; eauto using natLit_wf_mono, strLit_wf_mono.
  - eapply DefEq_app; eauto using natLit_wf_mono, strLit_wf_mono.
  - eapply DefEq_appIn; eauto using natLit_wf_mono, strLit_wf_mono.
  - eapply DefEq_pi; eauto using natLit_wf_mono, strLit_wf_mono.
  - eapply DefEq_lam; eauto using natLit_wf_mono, strLit_wf_mono.
  - eapply DefEq_lamProp; eauto using natLit_wf_mono, strLit_wf_mono.
  - eapply DefEq_lamConst; eauto using natLit_wf_mono, strLit_wf_mono.
  - eapply DefEq_eta; eauto using natLit_wf_mono, strLit_wf_mono.
  - eapply DefEq_etaProp; eauto using natLit_wf_mono, strLit_wf_mono.
  - eapply DefEq_proofIrrel; eauto using natLit_wf_mono, strLit_wf_mono.
  - eapply DefEqIn_of; eauto using natLit_wf_mono, strLit_wf_mono.
  - eapply DefEqIn_symm; eauto using natLit_wf_mono, strLit_wf_mono.
  - eapply DefEqIn_lam; eauto using natLit_wf_mono, strLit_wf_mono.
  - eapply DefEqIn_eta; eauto using natLit_wf_mono, strLit_wf_mono.
  - eapply Infer_bvar; eauto using natLit_wf_mono, strLit_wf_mono.
  - eapply Infer_sort; eauto using natLit_wf_mono, strLit_wf_mono.
  - eapply Infer_const; eauto using natLit_wf_mono, strLit_wf_mono.
  - eapply Infer_app; eauto using natLit_wf_mono, strLit_wf_mono.
  - eapply Infer_lam; eauto using natLit_wf_mono, strLit_wf_mono.
  - eapply Infer_pi; eauto using natLit_wf_mono, strLit_wf_mono.
  - eapply Infer_letE; eauto using natLit_wf_mono, strLit_wf_mono.
  - eapply Infer_litNat; eauto using natLit_wf_mono, strLit_wf_mono.
  - eapply Infer_litStr; eauto using natLit_wf_mono, strLit_wf_mono.
Qed.
Theorem infer_env_mono : forall small large, EnvIncludes small large ->
  forall G e T, Infer small G e T -> Infer large G e T.
Proof. intros small large hi; exact (proj2 (proj2 (proj2 (kernel_env_mono small large hi)))). Qed.
Theorem checked_closed_type_wellDenoted : forall {V} {ST : SetTheory V}
  small large (m : EnvModel large) fuel T,
  EnvIncludes small large -> checkClosedType fuel small T = true ->
  forall phi rho, WellDenoted (em_cval m) large phi rho T /\
    IsTy (interp (em_cval m) large phi rho T).
Proof.
  intros V ST small large m fuel T hi hc phi rho.
  destruct (checkClosedType_sound fuel small T hc) as [_ [s [u [ht hr]]]].
  pose proof (infer_env_mono small large hi [] T s ht) as ht'.
  pose proof (proj1 (kernel_env_mono small large hi) [] s (ESort u) hr) as hr'.
  destruct (mem_typeU_of large m phi (infer_sound large m phi [] T s ht')
    (red_sound large m phi [] s (ESort u) hr') (rho := rho) I) as [hw hm].
  split; [exact hw|exact (IsTy_of_mem_typeU hm)].
Qed.
Print Assumptions checked_closed_type_wellDenoted.
