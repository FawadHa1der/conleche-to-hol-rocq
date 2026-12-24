(** Allow independently chosen bits, arbitrary products and
    arbitrarily nested dependent cells. Conversion in any well-formed
    local context remembers every constructor and label. *)
From Stdlib Require Import List Arith Bool.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping TypingLemmas
  StrongTyping PatternConfluence EnvDeclTheory Inductive InjectivityPreservation.
From Joint Require Import Singleton ExecutableIota CallReader ArrowReader ArrowMachine
  PrefixMatchBridge PrefixMatchStream LimitDecl LimitHistory LimitDependent
  LimitGate LimitTelescope TwinTyped TwinHead TwinStep TwinCore BodyChecks
  Arrows WeakHead LabelledProgram ReadSubBeta JointPatterns JointNormal JointRest
  SwitchKey SwitchTyping DecisionPaint DecisionCost DecisionTree DecisionActive
  DecisionTrace NestedCore JointRoute DecisionTyping DecisionIndex SyncTyping
  JointPublic DecisionChurch SyncSample ShapeBase DLeafBase.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require MotiveDecl.
From Joint Require Import DLeafDecl DLeafExact.
From Joint Require DecisionRigid.

From Joint Require TwinSpectrumOpen ShapeDecl ShapeDeclExact MotiveDeclExact.

Inductive formula :=
| point (b:bool)
| quantify (a:formula)
| arrow (a b:formula).

Fixpoint denote (t:formula) : VExpr :=
  match t with
  | point d => DecisionChurch.fibre d
  | quantify a => cell_type (denote a) (denote a)
  | arrow a b => VForallE (denote a) (denote b)
  end.

Lemma stable t n p : vliftN n p (denote t) = denote t.
Proof.
  revert p. induction t as [d|a ia|a ia b ib];intro p;[destruct d;reflexivity| |].
  - cbn [denote]. unfold cell_type. cbn [vliftN]. now rewrite !ia.
  - cbn [denote vliftN]. now rewrite ia,ib.
Qed.

Section History.
Context {tr:list VDecl} {E:VEnv} (formed:chunks ds) (state:certified ds tr E).
Let wf := VEnvDeclsWF_to_VEnvWF (PrefixMatchBridge.history state).
Let inj := safe state.

Lemma proposition t G : VHasType E 0 G (denote t) (VSort VLZero).
Proof.
  revert G. induction t as [d|a ia|a ia b ib];intro G.
  - exact (DecisionChurch.domain formed state G d).
  - apply cell_prop;[apply ia|apply ia|unfold vlift;apply stable].
  - apply MotiveDeclExact.implication;auto.
Qed.

Lemma different G b d : VCtxWF E 0 G ->
  VIsDefEqU E 0 G (DecisionChurch.fibre b) (DecisionChurch.fibre d) -> b = d.
Proof.
  intros ctx eq.
  pose proof (VIsDefEqU_of_l wf inj ctx eq (DecisionChurch.domain formed state G b)) as typed.
  pose proof (proj2 (TwinHead.across formed state (rec_present twin) ctx typed)) as tags.
  assert (diff : ~VIsDefEqU E 0 G (P v) (Q v)).
  { intro h. pose proof (proj2 (proj1 (TwinSpectrumOpen.open_exact wf inj v ctx) h) []) as bad.
    discriminate. }
  destruct b,d;try reflexivity;exfalso;apply diff;[exact tags|exact (VIsDefEqU_symm tags)].
Qed.

Definition pred t := VForallE (denote t) (VSort VLZero).
Definition tail t := VForallE (pred t) (VApp (VBVar 0) (VBVar 1)).

Lemma pred_apart G t u : VCtxWF E 0 G ->
  ~VIsDefEqU E 0 G (pred t) (denote u).
Proof.
  intros ctx eq.
  pose proof (VHasType_forallE (proposition t G) (@VHasType_sort E 0 _ VLZero I)) as high.
  pose proof (VIsDefEqU_of_r wf inj ctx eq (proposition u G)) as low.
  pose proof (defeq_sort_inv inj ctx (VIsDefEq_uniqU wf inj ctx high (VIsDefEq_refl_l low)) []) as bad.
  discriminate.
Qed.

Lemma tail_apart G t u : VCtxWF E 0 G ->
  ~VIsDefEqU E 0 G (tail t) (denote u).
Proof.
  intros ctx eq. destruct u as [b|x|x y].
  - exact (DecisionRigid.no_pi formed state ctx (VIsDefEqU_symm eq)).
  - destruct (proj1 (VIsDefEqU_forallE_inv wf inj ctx eq)) as [a left].
    exact (@pred_apart G t x ctx (ex_intro _ _ left)).
  - destruct (proj1 (VIsDefEqU_forallE_inv wf inj ctx eq)) as [a left].
    exact (@pred_apart G t x ctx (ex_intro _ _ left)).
Qed.

Lemma apart G t x y : VCtxWF E 0 G ->
  ~VIsDefEqU E 0 G (denote (quantify t)) (denote (arrow x y)).
Proof.
  intros ctx eq. destruct (proj2 (VIsDefEqU_forallE_inv wf inj ctx eq)) as [a right].
  exact (@tail_apart _ t y (vctx_cons ctx (proposition t G)) (ex_intro _ _ right)).
Qed.

Theorem decode G t u : VCtxWF E 0 G ->
  VIsDefEqU E 0 G (denote t) (denote u) -> t = u.
Proof.
  revert G u. induction t as [b|l il|l il r ir];intros G [d|x|x y] cg eq.
  - f_equal. exact (@different G b d cg eq).
  - exfalso. exact (DecisionRigid.no_pi formed state cg eq).
  - exfalso. exact (DecisionRigid.no_pi formed state cg eq).
  - exfalso. exact (DecisionRigid.no_pi formed state cg (VIsDefEqU_symm eq)).
  - destruct (proj1 (VIsDefEqU_forallE_inv wf inj cg eq)) as [a left].
    f_equal. exact (il G x cg (ex_intro _ _ left)).
  - exfalso. exact (@apart G l x y cg eq).
  - exfalso. exact (DecisionRigid.no_pi formed state cg (VIsDefEqU_symm eq)).
  - exfalso. exact (@apart G x l r cg (VIsDefEqU_symm eq)).
  - destruct (VIsDefEqU_forallE_inv wf inj cg eq) as [[a left] [z right]].
    f_equal.
    + exact (il G x cg (ex_intro _ _ left)).
    + exact (ir _ y (vctx_cons cg (proposition l G)) (ex_intro _ _ right)).
Qed.

Theorem free G t u : VCtxWF E 0 G ->
  (VIsDefEqU E 0 G (denote t) (denote u) <-> t = u).
Proof.
  intro cg. split;[exact (@decode G t u cg)|intros <-].
  exact (ex_intro _ _ (proposition t G)).
Qed.
End History.

Print Assumptions stable.
Print Assumptions proposition.
Print Assumptions different.
Print Assumptions pred_apart.
Print Assumptions tail_apart.
Print Assumptions apart.
Print Assumptions decode.
Print Assumptions free.
