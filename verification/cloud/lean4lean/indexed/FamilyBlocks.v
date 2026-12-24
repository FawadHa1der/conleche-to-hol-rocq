(** Lift the generated dual, Hidden, Direct and Wrapped steps to the
    strengthened cancellation invariant. The derivability calculation
    for dual follows DualPrefix.safe_step, keeping the Schedule it uses. *)
From Stdlib Require Import List Bool Arith Lia.
From LeanPort Require Import Syntax Checker Declarations InductiveUtils Inductive
  SemanticModel DeclarativeTyping TypingLemmas PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import FamilySchedule Generated Prefix PureMoreTrace PureMoreTransport
  BlockWeakening SingletonBridge IotaBridge LimitDecl LimitTelescope LimitDependent
  LimitRaised LimitProject LimitGate DualOpen.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.


Lemma dual_schedule A F :
  VEnvWF A -> VDeclWF A (VDInduct (decl VLZero)) F ->
  Scheduled A (VDInduct (decl VLZero)).
Proof.
  intros wf step.
  apply (derivable_schedule step eq_refl). apply (proof_equations_ok wf step).
  intros M N D a1 b c df hd.
  pose proof (venv_add_const_vals_ordered c) as ord.
  assert (h : Base D).
  { constructor; apply (venv_ord_const ord).
    - apply (venv_ord_const (venv_add_const_vals_ordered b)).
      exact (@venv_add_const_vals_constants A [bVal] M a1 bVal (or_introl eq_refl)).
    - exact (@venv_add_const_vals_constants M [lVal;rVal] N b lVal (or_introl eq_refl)).
    - exact (@venv_add_const_vals_constants M [lVal;rVal] N b rVal
        (or_intror (or_introl eq_refl))). }
  assert (good : forall T, VHasType D 1 G T (VSort VLZero) ->
      VHasType D 1 [] (LimitTelescope.prod VLZero T) (VSort VLZero)).
  { intros T ty. eapply VDF_defeqDF; [|exact (VHasType_forallE (@tm D VLZero h I)
        (VHasType_forallE (tleft h) (VHasType_forallE (tright h) ty)))].
    apply VDF_sortDF; [cbn; repeat split; lia|exact I|intro; reflexivity]. }
  assert (m : VHasType D 1 G (VBVar 2) (LimitTelescope.motive VLZero)).
  { apply VDF_bvar. exact (VLookupSucc LimitTelescope.atR (VLookupSucc LimitTelescope.atL
      (VLookupZero (LimitTelescope.motive VLZero) []))). }
  destruct hd as [<-|[<-|[]]].
  - exact (good _ (VHasType_app (VHasType_app m (tp _)) (tl h _))).
  - exact (good _ (VHasType_app (VHasType_app m (tq _)) (tr h _))).
Qed.

From Joint Require Import Singleton SingletonStep PrefixMatchRead PrefixMatchBridge
  PrefixMatchAlias PrefixMatchStream PrefixMatchDelta FamilyHead TypedIotaBridge
  IndexedDecl Injectivity.

Lemma block_case P E F f : ready P E ->
  VDeclWF E (VDInduct (projected f)) F ->
  ready (VDInduct (projected f) = generated \/ P) F.
Proof.
  intros st step. inversion step;subst. destruct f as [[]|].
  - apply (@FamilySchedule.weaken P).
    + exact (supported_step st step (hidden_schedule (good st) ltac:(eassumption))).
    + intros [bad|p];[discriminate|exact p].
  - apply (@FamilySchedule.weaken True);[|auto].
    exact (@FamilySchedule.indexed P E F false 1 (VLParam 0) st (le_n 1) ltac:(assumption)).
  - apply (@FamilySchedule.weaken True);[|auto].
    exact (@FamilySchedule.indexed P E F true 0 VLZero st I ltac:(assumption)).
  - apply (@FamilySchedule.weaken P).
    + exact (supported_step st step (dual_schedule (good st) step)).
    + intros [bad|p];[discriminate|exact p].
Qed.

Definition basic d :=
  match d with VDAxiom _ | VDDef _ | VDOpaque _ | VDExample _ => True | _ => False end.

Lemma simple e d : read_plain e = Some d -> basic d.
Proof.
  unfold read_plain. destruct (signature e) as [cv|]; [|discriminate].
  destruct (decl_kind_of e), (decl_value e);try discriminate;
    try (destruct (CallReader.read (decl_params e) 0 e0); [|discriminate]);
    injection 1 as <-;exact I.
Qed.

Lemma supported P E F d :
  ready P E -> basic d -> VDeclWF E d F -> ready (d = generated \/ P) F.
Proof.
  intros st shape step. apply (@FamilySchedule.weaken P).
  - apply (supported_step st step). destruct d;try contradiction; exact I.
  - intros [->|p];[contradiction|exact p].
Qed.

Theorem history_ready ds : chunks ds -> forall tr E, scan ds = Some tr ->
  VEnvDeclsWF tr E -> ready (In generated tr) E.
Proof.
  induction 1 as [|f ds h ih|ds s n ps ty e h ih]; intros tr E parsed hist.
  - injection parsed as <-. inversion hist;subst. constructor.
    + exact VEnvWF_empty.
    + exact empty_injectivity.
    + exact (variables_pure VEP_empty).
    + contradiction.
  - rewrite block_read in parsed. destruct (scan ds) as [ts|]; [|discriminate].
    injection parsed as <-. inversion hist;subst.
    eapply block_case; [eapply ih; [reflexivity|eassumption]|eassumption].
  - assert (kind : width (entry s n ps ty e) = plain) by (destruct s;reflexivity).
    cbn [scan] in parsed. rewrite kind in parsed.
    destruct (read_plain (entry s n ps ty e)) as [d|] eqn:a; [|discriminate].
    destruct (scan ds) as [ts|]; [|discriminate]. injection parsed as <-.
    inversion hist;subst.
    eapply supported; [eapply ih; [reflexivity|eassumption]|exact (simple a)|eassumption].
Qed.

Print Assumptions dual_schedule.
Print Assumptions block_case.
Print Assumptions simple.
Print Assumptions supported.
Print Assumptions history_ready.
