(** Realizability of the extended history forces scope and freshness.
    Each new body is checked in the prior environment. *)
(** A complete synthesis test at the original bottom interpretation.
    Bottom itself is a product, but its domain is a sort. A translated
    argument can only have a type convertible to a product. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import Arrows StratChain Universal WeakHead LabelledProgram
  CallReader ArrowReader ArrowMachine.
From Joint Require DLeafSimple DLeafDecide DLeafMachine DLeafRealize SafeBeta.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import BottomWorld.

From Joint Require BottomProgram BottomAdmit BottomCompare BottomSelf BottomView.
From Joint Require Import PrefixMatchReplay PrefixMatchRead PrefixMatch PrefixMatchBridge
  PrefixMatchStream PrefixMatchAlias MotiveDeclHistory.
From Joint Require PrefixMatchInst BottomBatch BottomRun AfterBatch.

From Joint Require Import ReferenceType.
From Joint Require ReferenceInfer BottomCost BottomCheck BottomPublic AtomCost.
From LeanPort Require Import Primitives Declarations.

From Joint Require Import BottomView AtomCost BottomCost.
From Joint Require ReferenceHistory.

From Joint Require Import ReferencePublic BottomAdmit.
From Joint Require BottomEntry HorizonAdmit GateAdmit DLeafMachine AtomProof.

From Joint Require Import ReferenceAdmit.
From Joint Require LimitGate BottomHistory.

Lemma peel env n s p t a : realizable (extend env n s p t a) ->
  realizable env /\ find_decl n env=None /\ (s<>assumption -> Arrows.scoped 0 t).
Proof.
  intros (tr & E & parsed & history). unfold extend in parsed.
  pose proof (no_shadow (proj2 (PrefixMatch.from_history parsed history))) as unique.
  set (d:=entry s n [] (paint a) (call p t)) in *.
  assert (name : decl_name d=n) by (destruct s;reflexivity).
  cbn [map] in unique. rewrite name in unique.
  assert (free : find_decl n env=None).
  { destruct (find_decl n env) as [c|] eqn:hit;[|reflexivity].
    destruct (PrefixMatch.lookup hit) as [mem eq]. exfalso.
    apply (proj1 (proj1 (NoDup_cons_iff _ _) unique)). rewrite eq. now apply in_map. }
  assert (kind : width d=PrefixMatchRead.plain) by (destruct s;reflexivity).
  cbn [scan] in parsed. rewrite kind in parsed.
  destruct (read_plain d) as [decl|] eqn:step;[|discriminate].
  destruct (scan env) as [ts|] eqn:prev;[|discriminate].
  injection parsed as <-. split.
  - clear name. inversion history as [|A F head tail next old];subst. now exists ts,A.
  - split;[exact free|]. intro value. unfold d,read_plain in step.
    destruct s;[contradiction|..];destruct (LimitGate.signature _) as [c|];try discriminate;
      cbn [entry decl_kind_of decl_value decl_params] in step;
      cbn [call ReferenceInfer.ref CallReader.read] in step;
      destruct (CallReader.read [] 0 (body t)) as [x|] eqn:r;try discriminate;
      exact (DLeafMachine.read_scope r).
Qed.

Section Step.
Variables (e:environment) (n:name) (r:style) (a b:Arrows.tree) (v:expr).
Hypothesis hit : find_decl n e=Some (entry r n [] (paint (arr a b)) v).
Variables (tr:list VDecl) (E:VEnv).
Hypothesis state : certified e tr E.
Let wf := VEnvDeclsWF_to_VEnvWF (history state).
Let inj := safe state.

Lemma typed t c :
  VHasType E 0 [] (invoke n t) (A c) <->
  matches [] t a /\ BottomCompare.same b c=true.
Proof.
  change (@VHasType E 0 (telescope []) (invoke n t) (A c) <-> matches [] t a /\ BottomCompare.same b c=true).
  pose proof (@operator e n r a b v hit tr E state []) as op.
  rewrite (@principal E wf inj 0 [] n a b op t (A c)),
    (@rigid E wf inj 0 _ b c (valid wf 0 [])),BottomCompare.agrees. reflexivity.
Qed.

Theorem extension m s t c : s<>assumption ->
  (certifiable (extend e m s n t c) <->
   find_decl m e=None /\ matches [] t a /\ BottomCompare.same b c=true).
Proof.
  intro val. split.
  - intro yes. destruct (peel (realize yes)) as [_ [free scope]].
    split;[assumption|]. apply typed.
    exact (proj1 (certificate_iff state free (read_header c) (read_call n (scope val)) val) yes).
  - intros [free [ok eq]].
    assert (scope : Arrows.scoped 0 t) by exact (DLeafMachine.scope (AtomProof.of_synth ok)).
    apply (proj2 (certificate_iff state free (read_header c) (read_call n scope) val)).
    now apply typed.
Qed.

Theorem bridge m s t c f out : s<>assumption ->
  (admit f e (submit s m [] (paint c) (call n t))=Accept out <->
   out=extend e m s n t c /\ certifiable out /\ name_mem m reserved_names=false /\
   charge a b s t c<=f).
Proof.
  intro val. rewrite (@admission e n r a b v hit m s t c f out val).
  split.
  - intros (safe & free & ok & eq & room & ->).
    split;[reflexivity|]. split;[apply (extension m t c val)|];tauto.
  - intros (-> & cert & safe & room). apply (extension m t c val) in cert. tauto.
Qed.

End Step.

Print Assumptions peel.
Print Assumptions typed.
Print Assumptions extension.
Print Assumptions bridge.
