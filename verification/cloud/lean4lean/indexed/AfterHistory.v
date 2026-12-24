(** An exact history test even when the previous history is invalid,
    the new name is already used or the body is ill scoped. *)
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
From Joint Require Import AfterBase AfterWorld AfterAlgebra AfterProgram
  AtomView AtomAdmit MotiveDeclHistory.
From Joint Require DLeafMachine.

Lemma validation env : chunks env -> (certifiable env <-> realizable env).
Proof.
  intro formed. split;[apply realize|]. intros (tr & E & a & b).
  exists tr,E. exact (AfterBase.certify formed a b).
Qed.

Lemma peel env s n ps ty e : realizable (entry s n ps ty e::env) ->
  realizable env /\ find_decl n env = None /\
  (s<>assumption -> exists x, read ps 0 e = Some x).
Proof.
  intros (tr & E & scan_ok & hist).
  pose proof (no_shadow (proj2 (PrefixMatch.from_history scan_ok hist))) as nd.
  assert (name : decl_name (entry s n ps ty e)=n) by (destruct s;reflexivity).
  cbn [map] in nd. rewrite name in nd.
  assert (fresh : find_decl n env=None).
  { destruct (find_decl n env) as [d|] eqn:hit;[|reflexivity].
    destruct (PrefixMatch.lookup hit) as [mem eq]. exfalso.
    apply (proj1 (proj1 (NoDup_cons_iff _ _) nd)). rewrite eq. now apply in_map. }
  assert (kind : width (entry s n ps ty e) = PrefixMatchRead.plain) by (destruct s;reflexivity).
  cbn [scan] in scan_ok. rewrite kind in scan_ok.
  destruct (read_plain (entry s n ps ty e)) as [d|] eqn:decl;[|discriminate].
  destruct (scan env) as [ts|] eqn:parsed;[|discriminate].
  injection scan_ok as <-. split.
  - inversion hist as [|A B x xs step old];subst. now exists ts,A.
  - split;[exact fresh|]. intro val.
    destruct s;[contradiction|..];unfold read_plain in decl;
      destruct (LimitGate.signature _) as [c|];try discriminate;
      cbn [entry decl_kind_of decl_value decl_params] in decl;
      destruct (read ps 0 e);try discriminate;eexists;reflexivity.
Qed.

Section Labels.
Variable bit : nat -> bool.
Definition add env n s t a := entry s n [] (paint bit a) (body bit t)::env.

Section Base.
Context {env:environment} (formed:chunks env) (mem:In small env).

Theorem histories {tr E} (state:certified env tr E) {n} (free:find_decl n env=None) s t a :
  s<>assumption ->
  (realizable (add env n s t a) <-> DLeafDecide.synth bit [] t=Some (classify bit a)) /\
  (certifiable (add env n s t a) <-> DLeafDecide.synth bit [] t=Some (classify bit a)).
Proof.
  intro val.
  pose proof (AfterWorld.from_history formed mem state) as w.
  unfold add. rewrite (validation (constant_ok _ _ _ _ _ formed)).
  enough (criterion : realizable (entry s n [] (paint bit a) (body bit t)::env) <->
    DLeafDecide.synth bit [] t=Some (classify bit a)) by auto.
  split.
  - intro ok. destruct (proj2 (proj2 (peel ok)) val) as [x rx].
    pose proof (DLeafMachine.read_scope rx) as sc.
    apply (AfterProgram.accepted bit w).
    exact (proj1 (history_iff state free (read_header bit a) (@read_body bit t sc) val) ok).
  - intro ok.
    destruct (@DLeafDecide.witness bit [] t _ ok) as [T [source _]].
    pose proof (DLeafMachine.scope source) as sc.
    apply (proj2 (history_iff state free (read_header bit a) (@read_body bit t sc) val)).
    exact (proj1 (AfterProgram.accepted bit w [] t a) ok).
Qed.

Theorem exact n s t a : s<>assumption ->
  (realizable (add env n s t a) <->
    realizable env /\ find_decl n env=None /\
    DLeafDecide.synth bit [] t=Some (classify bit a)).
Proof.
  intro val. split.
  - intro ok. destruct (peel ok) as [old [fresh _]].
    split;[exact old|]. split;[exact fresh|].
    destruct (proj2 (validation formed) old) as (tr & E & state).
    exact (proj1 (proj1 (histories state fresh t a val)) ok).
  - intros [old [fresh ok]]. destruct (proj2 (validation formed) old) as (tr & E & state).
    exact (proj2 (proj1 (histories state fresh t a val)) ok).
Qed.
End Base.
End Labels.

Print Assumptions validation.
Print Assumptions peel.
Print Assumptions histories.
Print Assumptions exact.
