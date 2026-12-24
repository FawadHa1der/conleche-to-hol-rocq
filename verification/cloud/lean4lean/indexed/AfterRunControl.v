(** Two individually typable entries in a certified history. The
    would-be definition of Nat.add has an ordinary identity body.
    Its semantic declaration is valid. The public primitive policy
    prevents every execution order from installing it. *)
From Stdlib Require Import List Arith Bool Lia Sorting.Permutation.
From LeanPort Require Import Syntax Checker Primitives Declarations SemanticModel
  DeclarativeTyping TypingLemmas PatternConfluence EnvDeclTheory.
From Joint Require Import LimitDecl LimitGate PrefixMatchRead PrefixMatch
  PrefixMatchBridge PrefixMatchAlias PrefixMatchStream Arrows AtomView AtomAdmit
  MotiveDeclHistory AfterBase AfterHistory AfterBatch.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import BodyChecks AfterRun.
From Joint Require AfterRunHistory.

Definition atom := Arrows.leaf 0.
Definition bit (_:nat) := false.
Definition blocked := Build_item (primitive_name PNatAdd) (definition HintAbbrev)
  bit (Arrows.lam atom (var 0)) (arr atom atom).

Fixpoint chain d := match d with 0 => atom | S n => arr atom (chain n) end.
Fixpoint keep d : tm tree :=
  match d with 0 => var 0 | S n => Arrows.lam atom (keep n) end.
Definition slow := Build_item BodyChecks.fresh theorem bit (keep 4) (chain 4).

Lemma basic : chunks ds /\ In small ds /\ realizable ds.
Proof.
  destruct BodyChecks.checked as (_ & _ & _ & tr & E & _ & state & formed & _).
  split;[exact formed|]. split.
  - exact (proj1 (PrefixMatch.lookup (eq_refl : find_decl LimitDecl.nameF ds=Some small))).
  - apply realize. now exists tr,E.
Qed.

Theorem history_valid :
  certifiable (install ds [slow;blocked]) /\ certifiable (install ds [blocked;slow]).
Proof.
  destruct basic as [formed [mem old]].
  assert (valid : certifiable (install ds [slow;blocked])).
  { apply (certified_batch _ formed mem). split;[now apply (validation formed)|].
    unfold independent. split.
    - cbn [map]. constructor;[intros [bad|[]];discriminate|].
      constructor;[intros []|constructor].
    - constructor;[split;[reflexivity|right;reflexivity]|].
      constructor;[split;[reflexivity|right;reflexivity]|constructor]. }
  split;[exact valid|]. apply (proj1 (proj2 (AfterBatch.reorder formed mem (perm_swap blocked slow [])))).
  exact valid.
Qed.

Theorem never f out :
  execute f ds [slow;blocked] <> Accept out /\
  execute f ds [blocked;slow] <> Accept out.
Proof.
  assert (live : find_decl nameB ds=Some indB) by reflexivity.
  split; intro ok;apply (@AfterRun.accepted ds _ f out live) in ok as [_ [safe _]];
    rewrite Forall_forall in safe;
    assert (bad : allowed blocked) by (apply safe;cbn [In];auto);
    discriminate.
Qed.

(** Histories are newest first. Running the definition first reaches
    its primitive signature check. Running the theorem first exhausts
    fuel at three. A fourth unit suffices for the theorem alone. *)
Theorem boundary :
  limit [slow;blocked]=4 /\
  execute 3 ds [slow;blocked]=Reject TypeMismatch /\
  execute 3 ds [blocked;slow]=Decline OutOfFuel /\
  execute 4 ds [slow]=Accept (install ds [slow]) /\
  execute 4 ds [blocked;slow]=Reject TypeMismatch.
Proof. vm_compute. repeat split;reflexivity. Qed.

Print Assumptions history_valid.
Print Assumptions never.
Print Assumptions boundary.
