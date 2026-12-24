(** A semantic interface at the ordinary arrow atoms. No program,
    source typing or decision procedure occurs among the fields. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping PatternConfluence EnvDeclTheory Inductive InjectivityPreservation.
From Joint Require Import CallReader PrefixMatchReplay PrefixMatchRead PrefixMatch
  PrefixMatchBridge PrefixMatchAlias PrefixMatchStream FamilyBlocks LimitDecl LimitHistory
  LimitTelescope LimitDependent LimitGate TwinHead TwinTyped BodyChecks SwitchTyping
  DecisionChurch DLeafAlgebra DLeafSimple DLeafDecide Arrows LabelledProgram Universal.
From Joint Require TwinHeadCore TwinHeadSchedule DecisionRigid DecisionRigidBase
  DecisionRigidSteps TwinSpectrumOpen MotiveDeclExact DLeafExact DLeafPattern.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require MixedLookup.
From Joint Require Import AfterBase.

Record world (E:VEnv) : Prop := {
  well : VEnvWF E;
  injective : DefEqInjectivity E;
  has_family : venv_constants E nameB = Some (vcv_const bVal);
  splits : TwinHeadCore.uniform E nameB;
  rigid : forall us, DecisionRigidBase.disjoint E (VConst nameB us)
}.

Theorem from_history env tr E : chunks env -> In small env ->
  certified env tr E -> world E.
Proof.
  intros formed mem state.
  pose proof (PrefixMatchBridge.history state) as hist.
  pose proof (TwinHead.locate formed (parsed state) mem) as hit.
  pose proof (TwinHead.history_ready formed (parsed state) hist) as ready.
  destruct (TwinHeadSchedule.saved ready hit) as [_ [_ split]].
  constructor.
  - exact (VEnvDeclsWF_to_VEnvWF hist).
  - exact (safe state).
  - apply (proj2 (proj1 (effects (reconstruct hist)) bVal)).
    apply in_flat_map. exists TwinHead.generated. split;[exact hit|now left].
  - exact split.
  - exact (DecisionRigidSteps.family
      (DecisionRigid.invariant (n:=nameB) ltac:(discriminate) formed (parsed state) hist)
      (no_definition formed mem state)).
Qed.

Section Atoms.
Context {E:VEnv} (w:world E).
Let wf := well w.
Let inj := injective w.

Lemma index U G b : VHasType E U G (TwinTyped.tag b v) (LimitDecl.T v).
Proof.
  pose proof (Forall_cons v (I : vlevel_wf U v) (Forall_nil _)) as ls.
  destruct b.
  - exact (VIsDefEq_weak0 G (VEnvWF_closed wf) (VIsDefEq_instL ls (@tp E []))).
  - exact (VIsDefEq_weak0 G (VEnvWF_closed wf) (VIsDefEq_instL ls (@tq E []))).
Qed.

Lemma point_type G b : VHasType E 0 G (DecisionChurch.fibre b) (VSort VLZero).
Proof.
  exact (VHasType_app (@family_type E (has_family w) 0 v I G) (index 0 G b)).
Qed.

Theorem different G b d : VCtxWF E 0 G ->
  VIsDefEqU E 0 G (DecisionChurch.fibre b) (DecisionChurch.fibre d) -> b = d.
Proof.
  intros ctx eq.
  pose proof (VIsDefEqU_of_l wf inj ctx eq (point_type G b)) as typed.
  pose proof (proj2 (@splits E w [v] [v] _ G _ _ _ ctx typed)) as tags.
  assert (diff : ~VIsDefEqU E 0 G (P v) (Q v)).
  { intro h. pose proof (proj2 (proj1 (TwinSpectrumOpen.open_exact wf inj v ctx) h) []) as bad.
    discriminate. }
  destruct b,d;try reflexivity;exfalso;apply diff;[exact tags|exact (VIsDefEqU_symm tags)].
Qed.

Theorem no_pi G b A C : VCtxWF E 0 G ->
  ~ VIsDefEqU E 0 G (DecisionChurch.fibre b) (VForallE A C).
Proof. exact (@rigid E w [v] _ _ _ A C). Qed.
End Atoms.

Print Assumptions from_history.
Print Assumptions point_type.
Print Assumptions different.
Print Assumptions no_pi.
