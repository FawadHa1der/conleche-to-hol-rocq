(** Complete public check_defeq on global calls, including failures.
    The fuel characterization needs only the executable lookups.
    Declarative correspondence additionally uses a certified history. *)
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
From LeanPort Require Import Primitives.

From Joint Require Import BottomView AtomCost BottomCost.
From Joint Require ReferenceHistory.

From Joint Require Import ReferencePublic.
From Joint Require CallEqualRaw CallEqualCost.
From Joint Require CallEqualSemantic.

Definition forward_cost G n a b t u :=
  CallEqualCost.assess (call n t) (body u) (sample_at a b G t) (analyze G u).
Definition backward_cost G n a b t u :=
  CallEqualCost.assess (body u) (call n t) (analyze G u) (sample_at a b G t).
Definition pair_cost G n a b t m c d u :=
  CallEqualCost.assess (call n t) (call m u) (sample_at a b G t) (sample_at c d G u).

Section Signature.
Variables (env:environment) (n:name) (s:style) (a b:Arrows.tree) (value:expr).
Hypothesis hit : find_decl n env=Some (entry s n [] (paint (arr a b)) value).

Theorem forward G t u f :
  check_defeq f env [] (ctx G) (call n t) (body u) =
  CallEqualCost.response (forward_cost G n a b t u) f.
Proof.
  apply CallEqualCost.public.
  - exact (@CallEqualCost.named env n s a b value G t hit).
  - apply CallEqualCost.local.
  - intros rec k miss. unfold core_quick. rewrite miss. reflexivity.
Qed.

Theorem backward G t u f :
  check_defeq f env [] (ctx G) (body u) (call n t) =
  CallEqualCost.response (backward_cost G n a b t u) f.
Proof.
  apply CallEqualCost.public.
  - apply CallEqualCost.local.
  - exact (@CallEqualCost.named env n s a b value G t hit).
  - intros rec k miss. unfold core_quick. rewrite miss. destruct u;reflexivity.
Qed.

Theorem pair m mode c d value' G t u f :
  find_decl m env=Some (entry mode m [] (paint (arr c d)) value') ->
  check_defeq f env [] (ctx G) (call n t) (call m u) =
  CallEqualCost.response (pair_cost G n a b t m c d u) f.
Proof.
  intro hit'. apply CallEqualCost.public.
  - exact (@CallEqualCost.named env n s a b value G t hit).
  - exact (@CallEqualCost.named env m mode c d value' G u hit').
  - intros rec k miss. unfold core_quick. rewrite miss. reflexivity.
Qed.

Variables (tr:list VDecl) (E:VEnv).
Hypothesis state : certified env tr E.
Let wf := VEnvDeclsWF_to_VEnvWF (history state).
Let inj := safe state.

Lemma describes G t : CallEqualSemantic.describes E G (invoke n t) (sample_at a b G t).
Proof.
  apply (@CallEqualSemantic.named E wf inj G n a b t).
  exact (@ReferencePublic.operator env n s a b value hit tr E state G).
Qed.

Theorem forward_exact G t u f :
  check_defeq f env [] (ctx G) (call n t) (body u)=Accept tt <->
  fst (forward_cost G n a b t u)<=f /\
  VIsDefEqU E 0 (telescope G) (invoke n t) (labelled B u).
Proof.
  rewrite forward. unfold forward_cost. rewrite CallEqualCost.accepted.
  now rewrite (@CallEqualSemantic.equivalent E wf inj G _ _ _ _
    (describes G t) (@CallEqualSemantic.local E wf inj G u)).
Qed.

Theorem backward_exact G t u f :
  check_defeq f env [] (ctx G) (body u) (call n t)=Accept tt <->
  fst (backward_cost G n a b t u)<=f /\
  VIsDefEqU E 0 (telescope G) (labelled B u) (invoke n t).
Proof.
  rewrite backward. unfold backward_cost. rewrite CallEqualCost.accepted.
  now rewrite (@CallEqualSemantic.equivalent E wf inj G _ _ _ _
    (@CallEqualSemantic.local E wf inj G u) (describes G t)).
Qed.

Theorem pair_exact m mode c d value' G t u f :
  find_decl m env=Some (entry mode m [] (paint (arr c d)) value') ->
  (check_defeq f env [] (ctx G) (call n t) (call m u)=Accept tt <->
   fst (pair_cost G n a b t m c d u)<=f /\
   VIsDefEqU E 0 (telescope G) (invoke n t) (invoke m u)).
Proof.
  intro hit'. rewrite (@pair m mode c d value' G t u f hit').
  unfold pair_cost. rewrite CallEqualCost.accepted.
  pose proof (@ReferencePublic.operator env m mode c d value' hit' tr E state G) as op.
  now rewrite (@CallEqualSemantic.equivalent E wf inj G _ _ _ _
    (describes G t) (@CallEqualSemantic.named E wf inj G m c d u op)).
Qed.

End Signature.

Print Assumptions forward.
Print Assumptions backward.
Print Assumptions pair.
Print Assumptions describes.
Print Assumptions forward_exact.
Print Assumptions backward_exact.
Print Assumptions pair_exact.
