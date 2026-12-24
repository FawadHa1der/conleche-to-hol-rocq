(** One certified table distinguishes the two checker modes even
    though every call is elaborated from the same identity.
    No expansion of a long concrete term in the proof is required. *)
From Stdlib Require Import List Arith Lia Bool NArith.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy WhnfPolicy
  SemanticModel DeclarativeTyping TypingLemmas SubstTheory StrongTyping
  PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import Arrows Universal WeakHead LabelledProgram CallReader ArrowReader
  ArrowMachine BottomWorld PrefixMatchAlias BottomView BottomSelf.
From Joint Require ReferenceWhnf BottomRawInfer ExecutableIota Reopen Scott.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

From Joint Require PolicyHead PolicyCore.
From Joint Require Import SpineInfer.

From Joint Require PolicyLocal.
Local Abbreviation go := PolicyLocal.step.

From Joint Require Import PolicyLink.

From Joint Require Import PolicyRounds.

From Joint Require Import PolicyImage.

From Joint Require Import MotiveDeclHistory.
From Joint Require PolicyNative PolicyTrace PolicyScott.
Local Abbreviation D := PolicyNative.D.
Definition relay b := bind_head
  (link (PolicyNative.hook true) (D b) (D b)) PolicyNative.exposed None.
Definition chain b n := repeat (relay b) n.

Lemma known_chain b n : Forall (known (PolicyNative.table b true)) (chain b n).
Proof.
  induction n as [|n ih];constructor;[|assumption].
  split;[apply PolicyNative.op|exact I].
Qed.

Lemma length_chain b n : used (chain b n)=n /\ target (chain b n)=input.
Proof.
  induction n as [|n [len live]];[now split|].
  change (S (used (chain b n))=S n /\ target (chain b n)=input).
  now rewrite len.
Qed.

Lemma limits : normal_whnf_rounds<eager_whnf_rounds.
Proof. apply Nat.ltb_lt. vm_compute. reflexivity. Qed.

Theorem window b n mode ps g k p t :
  slots g k -> Arrows.scoped k t ->
  ((exists y,returns mode (PolicyNative.table b true) ps g (chain b (S n)) (emit p t) y)
   <-> S n<whnf_round_limit mode /\ wh_halts (forget t)).
Proof.
  intros sg sc.
  rewrite (@PolicyTrace.halts mode (PolicyNative.table b true) ps g k p t
      (relay b) (chain b n) sg sc (known_chain b (S n))).
  unfold within. change (used (chain b (S n)) < whnf_round_limit mode /\
    PolicyTrace.observes (target (chain b (S n))) (forget t) <-> S n<whnf_round_limit mode /\ wh_halts (forget t)).
  rewrite (proj1 (length_chain b (S n))),(proj2 (length_chain b (S n))). reflexivity.
Qed.

Theorem gap b ps g :
  let env:=PolicyNative.table b true in
  let w:=chain b normal_whnf_rounds in
  let x:=body (ident b) in
  certifiable env /\
  (~exists y,returns NormalReduction env ps g w x y) /\
  returns EagerReduction env ps g w x x.
Proof.
  intros env w x. split;[apply PolicyNative.certified_table|].
  assert (pg:program g x) by
    (exists 0,bottom,(ident b);split;[intros i lt;lia|split;[cbn;lia|reflexivity]]).
  assert (both:forall mode y,returns mode env ps g w x y <->
    normal_whnf_rounds<whnf_round_limit mode /\ image x y).
  { intros mode y. destruct (length_chain b normal_whnf_rounds) as [len live].
    change (used w=normal_whnf_rounds) in len. change (target w=input) in live.
    assert (ex:returns mode env ps g w x y <-> within mode w /\ output (target w) x y).
    { apply (@exact mode env ps g (relay b) (chain b (Nat.pred normal_whnf_rounds)) x y
      pg (known_chain b normal_whnf_rounds)). }
    rewrite ex,live. unfold within. rewrite len. reflexivity. }
  split.
  - intros [y ok]. apply both in ok as [bad _]. exact (Nat.lt_irrefl _ bad).
  - apply both. split;[exact limits|]. split;[constructor|intros z step;inversion step].
Qed.

Print Assumptions known_chain.
Print Assumptions length_chain.
Print Assumptions limits.
Print Assumptions window.
Print Assumptions gap.
