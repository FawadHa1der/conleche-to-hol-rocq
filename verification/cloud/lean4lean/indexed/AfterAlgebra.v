(** Decoding the entire dependent formula grammar now depends only
    on the atom interface. In particular a quantified cell cannot be
    confused with an ordinary arrow, even in an open context. *)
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
From Joint Require Import AfterWorld.

Section Decode.
Context {E:VEnv} (w:world E).
Let wf := well w.
Let inj := injective w.

Lemma proposition G t : VHasType E 0 G (denote t) (VSort VLZero).
Proof.
  revert G. induction t as [b|x ih|x ix y iy];intro G.
  - apply (point_type w).
  - apply DLeafExact.cell_prop;[apply ih|apply ih|unfold vlift;apply stable].
  - apply MotiveDeclExact.implication;auto.
Qed.

Lemma product G X Y X' Y' : VCtxWF E 0 G ->
  VIsDefEqU E 0 G (VForallE X Y) (VForallE X' Y') ->
  VIsDefEqU E 0 G X X' /\ VIsDefEqU E 0 (X::G) Y Y'.
Proof.
  intros valid eq.
  destruct (VIsDefEqU_forallE_inv wf inj valid eq) as [[s left] [t right]].
  split;eexists;eassumption.
Qed.

Lemma separate G t x y : VCtxWF E 0 G ->
  ~VIsDefEqU E 0 G (denote (quantify t)) (denote (arrow x y)).
Proof.
  intros ctx eq.
  pose proof (proj2 (product ctx eq)) as body.
  pose proof (vctx_cons ctx (proposition G t)) as ext.
  assert (apart : forall z, ~VIsDefEqU E 0 (denote t::G) (DLeafAlgebra.pred t) (denote z)).
  { intros z same.
    pose proof (VHasType_forallE (proposition (denote t::G) t)
      (@VHasType_sort E 0 _ VLZero I)) as high.
    pose proof (VIsDefEqU_of_r wf inj ext same (proposition _ z)) as low.
    pose proof (defeq_sort_inv inj ext
      (VIsDefEq_uniqU wf inj ext high (VIsDefEq_refl_l low)) []) as bad.
    discriminate. }
  destruct y as [b|a|a c].
  - exact (no_pi w (b:=b) ext (VIsDefEqU_symm body)).
  - exact (apart a (proj1 (product ext body))).
  - exact (apart a (proj1 (product ext body))).
Qed.

Theorem decode G t u : VCtxWF E 0 G ->
  VIsDefEqU E 0 G (denote t) (denote u) -> t=u.
Proof.
  revert G u. induction t as [b|l il|l il r ir];intros G [d|x|x y] ctx eq.
  - f_equal. exact (different w (b:=b) (d:=d) ctx eq).
  - exfalso. exact (no_pi w (b:=b) ctx eq).
  - exfalso. exact (no_pi w (b:=b) ctx eq).
  - exfalso. exact (no_pi w (b:=d) ctx (VIsDefEqU_symm eq)).
  - f_equal. exact (il G x ctx (proj1 (product ctx eq))).
  - exfalso. exact (@separate G l x y ctx eq).
  - exfalso. exact (no_pi w (b:=d) ctx (VIsDefEqU_symm eq)).
  - exfalso. exact (@separate G x l r ctx (VIsDefEqU_symm eq)).
  - destruct (product ctx eq) as [left right]. f_equal.
    + exact (il G x ctx left).
    + exact (ir _ y (vctx_cons ctx (proposition G l)) right).
Qed.

Theorem free G t u : VCtxWF E 0 G ->
  (VIsDefEqU E 0 G (denote t) (denote u) <-> t=u).
Proof.
  intro ctx. split;[exact (@decode G t u ctx)|intros <-].
  exact (ex_intro _ _ (proposition G t)).
Qed.
End Decode.

Print Assumptions proposition.
Print Assumptions separate.
Print Assumptions decode.
Print Assumptions free.
