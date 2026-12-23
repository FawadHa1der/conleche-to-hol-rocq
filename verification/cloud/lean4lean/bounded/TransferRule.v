(** Transport to a smaller theory. It suffices that one closed equation,
    without any constants, erases the motive rank. The intermediate
    environment has just that equation and the four new signatures.
    No product or sort injectivity is assumed. *)
From Stdlib Require Import List.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping
  TypingLemmas PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import ProofBranches Elimination ErasedRank GenericRank
  Pullback PullTrace PureMoreTransport.
Import ListNotations Branches Elim.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma iotas_by_erasure E U v :
  VEnvWF E -> Base E -> vlevel_wf U v ->
  venv_constants E nameF = Some (constant U v) ->
  erased_rank E U v -> forall df, In df (vid_iotas (decl U v)) -> Derivable E df.
Proof.
  intros wf h w known erase.
  pose proof (dependent_wf h w) as wg.
  pose proof (partial wf known) as rec.
  assert (lk : VLookup (ctx v) 2 (motive v)) by (unfold ctx; vlk).
  assert (rule_eq : forall x i, VHasType E U (ctx v) x B ->
      VHasType E U (ctx v) (VBVar i) (family 2 x) ->
      Derivable E (rule U v x i)).
  { intros x i tx ti.
    pose proof (VHasType_app rec tx) as app.
    change (VHasType E U (ctx v) (call U x) (family 2 (vliftN 0 0 x))) in app.
    rewrite vliftN_zero in app.
    pose proof (erase _ _ _ _ wg (tfamily lk tx) app ti) as body.
    exact (VDF_lamDF (tm h w []) (VDF_lamDF (tleft h) (VDF_lamDF (tright h) body))). }
  intros df [<-|[<-|[]]].
  - exact (rule_eq L 1 (tl h _) (@fst_typed E U v)).
  - exact (rule_eq R 0 (tr h _) (@snd_typed E U v)).
Qed.

(* [extend] is used only at fresh names. The [a], [b], [c] equalities
   below check every insertion against LeanPort's partial operation. *)
Local Definition extend (E:VEnv) (cv:VConstVal) :=
  Build_VEnv (fun n => if name_eqb n (vcv_name cv) then Some (vcv_const cv)
                       else venv_constants E n) (venv_defeqs E).

(** Keep the factorization for properties requiring several judgments
    in a common context. A Pull alone may translate them differently. *)
Inductive Factor (D : VEnv) : VEnv -> Prop :=
| factor_intro E P : VEnvWF P -> IncludedTheory E P -> Factor D P -> Factor D E
| factor_const E P cs : VEnvWF P -> Factor D P ->
    (forall cv, In cv cs -> VConstantWF P (vcv_const cv)) ->
    venv_add_const_vals P cs = Some E -> Factor D E
| factor_nil : Factor D D.

Lemma factor_pull D E : Factor D E -> Pull E D.
Proof.
  intro h. induction h.
  - intros W G x y T wg eq.
    exact (IHh W G x y T (theory_context H0 wg) (H0 W G x y T eq)).
  - eapply pull_compose; [exact (pull_constants H H0 H1)|exact IHh].
  - subst. apply pull_id.
Qed.

Theorem factor_erasing_rule E U v df :
  vlevel_wf U v -> venv_add_induct venv_empty (decl U v) = Some E ->
  let D := venv_add_defeq venv_empty df in
  VEnvWF D -> projections_equal D U v -> Factor D E.
Proof.
  intros w add D wd eq.
  set (M := extend D bVal).
  set (N := extend (extend M lVal) rVal).
  set (P := extend N (recVal U v)).
  assert (a : venv_add_const_vals D [bVal] = Some M) by reflexivity.
  assert (b : venv_add_const_vals M [lVal;rVal] = Some N) by reflexivity.
  assert (c : venv_add_const_vals N [recVal U v] = Some P) by reflexivity.
  assert (ta : forall cv, In cv [bVal] -> VConstantWF D (vcv_const cv)).
  { intros cv [<-|[]]. split; [exists (VLSucc VLZero); apply VHasType_sort|]; exact I. }
  destruct (venv_add_const_vals_wf wd ta a) as [wm dm].
  assert (tb' : forall cv, In cv [lVal;rVal] -> VConstantWF M (vcv_const cv)).
  { assert (hs : VConstantWF M cSig).
    { split; [exists VLZero|exact I].
      exact (@VHasType_const M 0 [] nameB bSig [] eq_refl (Forall_nil _) eq_refl). }
    intros cv [<-|[<-|[]]]; exact hs. }
  destruct (venv_add_const_vals_wf wm tb' b) as [wn mn].
  assert (tc : forall cv, In cv [recVal U v] -> VConstantWF N (vcv_const cv)).
  { intros cv [<-|[]]. apply recursor_typed; [constructor; reflexivity|exact w]. }
  destruct (venv_add_const_vals_wf wn tc c) as [wp np].
  assert (dp : venv_ordered D P) by exact (venv_ordered_trans dm (venv_ordered_trans mn np)).
  assert (ep : projections_equal P U v) by exact (VEnvOrdered_preserve_VIsDefEq dp eq).
  pose proof (proj2 (erased_rank_iff wp w) (proj1 (projections_iff wp w) ep)) as er.
  assert (base : Base P) by (constructor; reflexivity).
  pose proof (@iotas_by_erasure P U v wp base w eq_refl er) as rules.
  assert (incl : IncludedTheory E P).
  { apply theory_inclusion; [exact wp| |].
    - cbn in add. inversion add; subst E. intros n ci h. exact h.
    - cbn in add. inversion add; subst E. intros d [->|[->|[]]]; apply rules; cbn; auto. }
  eapply factor_intro; [exact wp|exact incl|].
  eapply factor_const; [exact wn| |exact tc|exact c].
  eapply factor_const; [exact wm| |exact tb'|exact b].
  eapply factor_const; [exact wd|apply factor_nil|exact ta|exact a].
Qed.

Print Assumptions iotas_by_erasure.
Print Assumptions factor_pull.
Print Assumptions factor_erasing_rule.
