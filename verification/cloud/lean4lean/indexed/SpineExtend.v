(** Certification of a single heterogeneous declaration. The reverse
    direction recovers freshness from the history and scope by parsing. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy
  SemanticModel DeclarativeTyping TypingLemmas SubstTheory StrongTyping
  PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import Arrows StratChain Universal WeakHead LabelledProgram
  CallReader ArrowReader ArrowMachine.
From Joint Require DLeafSimple DLeafDecide DLeafMachine DLeafRealize SafeBeta.
From Joint Require Import BottomWorld PrefixMatchAlias BottomView AtomCost BottomCost.
From Joint Require AtomView BottomProgram BottomAdmit BottomCompare BottomInfer
  BottomCheck BottomPublic CrossBase ReferenceInfer ReferencePublic.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import PrefixMatchReplay PrefixMatchRead PrefixMatch PrefixMatchBridge
  PrefixMatchStream MotiveDeclHistory SpineInfer.
From LeanPort Require Import Primitives.
From Joint Require BottomEntry HorizonAdmit GateAdmit DLeafMachine AtomProof
  SpineType LimitGate BottomHistory.
From Joint Require Import SpineAdmit.

Lemma peel env n s es t a : realizable (extend env n s es t a) ->
  realizable env /\ find_decl n env=None /\ (s<>assumption -> Arrows.scoped 0 t).
Proof.
  intros (tr & E & parsed & history). unfold extend in parsed.
  pose proof (no_shadow (proj2 (PrefixMatch.from_history parsed history))) as unique.
  set (d:=entry s n [] (paint a) (term es t)) in *.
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
      destruct (CallReader.read [] 0 (term es t)) as [x|] eqn:r;try discriminate;
      exact (SpineAdmit.scope r).
Qed.

Section Step.
Variables (e:environment) (tr:list VDecl) (E:VEnv).
Hypothesis state : certified e tr E.
Variable es:list edge.
Hypothesis hit:Forall (found e) es.
Let wf := VEnvDeclsWF_to_VEnvWF (history state).
Let inj := safe state.

Lemma typed t c : fits es t c <-> VHasType E 0 [] (readback es t) (A c).
Proof.
  exact (@SpineType.accepted E wf inj 0 [] es t c (@SpineType.lookup e tr E [] es state hit)).
Qed.

Theorem extension m s t c : s<>assumption ->
  (certifiable (extend e m s es t c) <->
   find_decl m e=None /\ fits es t c).
Proof.
  intro val. split.
  - intro yes. destruct (peel (realize yes)) as [_ [free sc]].
    split;[assumption|]. apply typed.
    exact (proj1 (certificate_iff state free (BottomAdmit.read_header c) (@reads es t (sc val)) val) yes).
  - intros [free ok].
    apply (proj2 (certificate_iff state free (BottomAdmit.read_header c) (@reads es t (closed ok)) val)).
    now apply typed.
Qed.

Theorem bridge m s t c f out : s<>assumption ->
  (admit f e (request m s es t c)=Accept out <->
   out=extend e m s es t c /\ certifiable out /\ name_mem m reserved_names=false /\
   charge s es t c<=f).
Proof.
  intro val. rewrite (@admission e m s es t c f out hit val).
  split.
  - intros (safe & free & ok & room & ->).
    split;[reflexivity|]. split;[apply (extension m t c val)|];tauto.
  - intros (-> & cert & safe & room). apply (extension m t c val) in cert. tauto.
Qed.

End Step.

Print Assumptions peel.
Print Assumptions typed.
Print Assumptions extension.
Print Assumptions bridge.
