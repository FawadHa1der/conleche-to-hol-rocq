(** Positive boundary for actual LeanPort declaration traces. A checked
    trace may use constants, definitions, Quot, and inductive or mutual
    declarations whose new equations are derivable after adding their
    constants. This last condition is sufficient only, and is *not* implied
    by VDeclWF. In particular it holds for an empty list of iota rules. *)
From Stdlib Require Import List.
From LeanPort Require Import Syntax Universes SemanticModel DeclarativeTyping
  TypingLemmas PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import Pullback.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition Derivable (E : VEnv) (df : VDefEq) :=
  VIsDefEq E (vdf_uvars df) [] (vdf_lhs df) (vdf_rhs df) (vdf_type df).

Lemma erase_derivable E df :
  VEnvWF E -> Derivable E df ->
  forall U G x y T, VIsDefEq (venv_add_defeq E df) U G x y T ->
    VIsDefEq E U G x y T.
Proof.
  intros wf known U G x y T h. induction h.
  - now apply VDF_bvar.
  - now apply VDF_symm.
  - eapply VDF_trans; eassumption.
  - now apply VDF_sortDF.
  - eapply VDF_constDF; eassumption.
  - eapply VDF_appDF; eassumption.
  - eapply VDF_lamDF; eassumption.
  - eapply VDF_forallEDF; eassumption.
  - eapply VDF_defeqDF; eassumption.
  - now apply VDF_beta.
  - now apply VDF_eta.
  - eapply VDF_proofIrrel; eassumption.
  - destruct H as [-> | old].
    + apply (VIsDefEq_weak0 G (VEnvWF_closed wf)).
      exact (VIsDefEq_instL H0 known).
    + eapply VDF_extra; eassumption.
Qed.

Lemma pull_derivable E df :
  VEnvWF E -> Derivable E df -> Pull (venv_add_defeq E df) E.
Proof.
  intros wf known U G x y T wg h.
  apply pull_id; [|exact (erase_derivable wf known h)].
  clear h. induction G as [|A G ih]; [exact I|].
  destruct wg as [tail [u a]]. split; [now apply ih|].
  exists u. exact (erase_derivable wf known a).
Qed.

Lemma pull_derivables E dfs :
  VEnvWF E -> (forall df, In df dfs -> VDefEqWF E df) ->
  (forall df, In df dfs -> Derivable E df) ->
  Pull (venv_add_raw_defeqs E dfs) E.
Proof.
  revert E. induction dfs as [|d rest ih]; intros E wf wd eqs.
  - apply pull_id.
  - cbn. eapply pull_compose; [|exact (pull_derivable wf (eqs _ (or_introl eq_refl)))].
    apply ih.
    + exact (VEnvWF_add_defeq wf (wd _ (or_introl eq_refl))).
    + intros j hj. exact (VDefEqWF_mono (venv_add_defeq_ordered _ _) (wd j (or_intror hj))).
    + intros j hj. exact (VEnvOrdered_preserve_VIsDefEq
        (venv_add_defeq_ordered _ _) (eqs j (or_intror hj))).
Qed.

Lemma pull_constants E cs F :
  VEnvWF E -> (forall cv, In cv cs -> VConstantWF E (vcv_const cv)) ->
  venv_add_const_vals E cs = Some F -> Pull F E.
Proof.
  revert E. induction cs as [|c rest ih]; intros E wf wc add.
  - cbn in add. inversion add. apply pull_id.
  - cbn in add.
    destruct (venv_add_const E (vcv_name c) (vcv_const c)) as [M|] eqn:a; [|discriminate].
    pose proof (wc c (or_introl eq_refl)) as typed.
    eapply pull_compose; [|exact (@pull_constant _ _ _ _ wf typed a)].
    eapply ih; [eapply VEnvWF_add_const; eassumption | | exact add].
    intros j hj. exact (VConstantWF_mono (venv_add_const_ordered _ _ _ a)
                          (wc j (or_intror hj))).
Qed.

Definition EquationsOK (E : VEnv) (d : VDecl) : Prop :=
  match d with
  | VDInduct i =>
      forall M N P,
        venv_add_const_vals E (ind_type_consts i) = Some M ->
        venv_add_const_vals M (ind_ctor_consts i) = Some N ->
        venv_add_const_vals N (vid_recs i) = Some P ->
        forall df, In df (vid_iotas i) -> Derivable P df
  | VDMutualDef ds =>
      forall M, venv_add_consts E ds = Some M ->
        forall dv, In dv ds -> Derivable M (vdef_to_defeq dv)
  | _ => True
  end.

Theorem pull_decl E d F :
  VEnvWF E -> VDeclWF E d F -> EquationsOK E d -> Pull F E.
Proof.
  intros wf step. destruct step; cbn [EquationsOK]; intro ok.
  - exact (@pull_constant _ _ _ _ wf H H0).
  - exact (@pull_definition _ _ _ wf H H0).
  - destruct (venv_add_consts_wf wf H H0) as [wf' _].
    eapply pull_compose with (F := env').
    + apply pull_derivables; [exact wf'| |].
      * intros df hd. apply in_map_iff in hd as [dv [<- hin]].
        exact (VDefValWF_to_VDefEqWF wf' (venv_add_consts_constants H0 hin) (H1 dv hin)).
      * intros df hd. apply in_map_iff in hd as [dv [<- hin]].
        exact (ok _ H0 dv hin).
    + eapply pull_constants; [exact wf| |exact H0].
      intros cv hc. apply in_map_iff in hc as [dv [<- hin]]. exact (H dv hin).
  - exact (@pull_constant _ _ _ _ wf (VDefValWF_to_VConstantWF wf H) H0).
  - apply pull_id.
  - exact (pull_quotient wf H H0).
  - unfold venv_add_induct in H0.
    destruct (venv_add_const_vals env (ind_type_consts decl)) as [M|] eqn:a; [|discriminate].
    destruct (venv_add_const_vals M (ind_ctor_consts decl)) as [N|] eqn:b; [|discriminate].
    destruct (venv_add_const_vals N (vid_recs decl)) as [P|] eqn:c; [|discriminate].
    inversion H0; subst env'.
    pose proof (vid_wf_types H) as ta.
    pose proof (vid_wf_ctors H a) as tb.
    pose proof (vid_wf_recs H a b) as tc.
    pose proof (proj1 (venv_add_const_vals_wf wf ta a)) as wm.
    pose proof (proj1 (venv_add_const_vals_wf wm tb b)) as wn.
    pose proof (proj1 (venv_add_const_vals_wf wn tc c)) as wp.
    exact (pull_compose (pull_derivables wp (vid_wf_iotas H a b c) (ok _ _ _ eq_refl b c))
          (pull_compose (pull_constants wn tc c)
          (pull_compose (pull_constants wm tb b) (pull_constants wf ta a)))).
Qed.

Inductive PullTrace : list VDecl -> VEnv -> Prop :=
| pull_begin : PullTrace [] venv_empty
| pull_step E d F ds : PullTrace ds E -> VDeclWF E d F ->
    EquationsOK E d -> PullTrace (d :: ds) F.

Lemma pull_trace_original ds E : PullTrace ds E -> VEnvDeclsWF ds E.
Proof. induction 1; [constructor|eapply VEnvDeclsWF_decl; eassumption]. Qed.

Theorem pull_trace ds E : PullTrace ds E -> Pull E venv_empty.
Proof.
  induction 1 as [|E d F ds prev ih step ok]; [apply pull_id|].
  exact (pull_compose (pull_decl (VEnvDeclsWF_to_VEnvWF (pull_trace_original prev))
                      step ok) ih).
Qed.

(** Easily decidable sufficient restriction on the declaration list. *)
Definition no_fresh_equations (d : VDecl) : bool :=
  match d with
  | VDMutualDef (_ :: _) => false
  | VDInduct {| vid_iotas := _ :: _ |} => false
  | _ => true
  end.

Lemma no_fresh_ok E d : no_fresh_equations d = true -> EquationsOK E d.
Proof.
  destruct d; try (intros; exact I).
  - destruct v as [u p ts rs [|df rest]]; [|discriminate].
    intros _ M N P _ _ _ j hj. inversion hj.
  - destruct l; [|discriminate]. intros _ M _ j hj. inversion hj.
Qed.

Theorem pull_checked_trace ds E :
  VEnvDeclsWF ds E -> forallb no_fresh_equations ds = true -> PullTrace ds E.
Proof.
  induction 1 as [|E F d ds step prev ih]; intro ok; [constructor|].
  apply Bool.andb_true_iff in ok as [hd hr].
  exact (pull_step (ih hr) step (@no_fresh_ok E d hd)).
Qed.

Corollary pull_eq_quotient :
  exists E, VEnvDeclsWF [VDQuot; VDInduct eqInductDecl] E /\
    venv_defeqs E quotDefEq /\ Pull E venv_empty.
Proof.
  destruct nonvacuous_eq_and_quot_trace as [E [trace [_ [_ [_ [_ [_ [_ eq]]]]]]]].
  exists E. split; [exact trace|]. split; [exact eq|].
  exact (pull_trace (pull_checked_trace trace eq_refl)).
Qed.

Print Assumptions erase_derivable.
Print Assumptions pull_decl.
Print Assumptions pull_trace_original.
Print Assumptions pull_trace.
Print Assumptions pull_checked_trace.
Print Assumptions pull_eq_quotient.
