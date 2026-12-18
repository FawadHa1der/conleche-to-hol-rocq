(* The induction interface for a fuelled, executable conversion test. *)
From Stdlib Require Export List Arith.PeanoNat Lia.
From LeanPort Require Export SemanticModel DeclarativeTyping TypingLemmas StrongTyping SubstTheory PatternConfluence.
From Joint Require Export NestNeutral NestSpine StrengthNorm StrengthNormLemmas StrengthBounds SubjectSpine.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition CompareFn := nat -> list VExpr -> VExpr -> VExpr -> option bool.
Definition Settles (r : nat -> option bool) (P : Prop) :=
  exists b k, (forall n, k <= n -> r n = Some b) /\ (b = true <-> P).
Definition Success (c : CompareFn) k :=
  forall U G x y T d e, d + e < k ->
  VCtxWF venv_empty U G ->
  VHasType venv_empty U G x T -> VHasType venv_empty U G y T ->
  Bound U G x d -> Bound U G y e ->
  Settles (fun n => c n G x y) (VIsDefEqU venv_empty U G x y).
Definition optAnd (a b : option bool) : option bool :=
  match a with Some true => b | Some false => Some false | None => None end.

Lemma settles_iff {r P Q} : Settles r P -> (P <-> Q) -> Settles r Q.
Proof.
  intros (b & k & run & hp) hq. exists b, k. tauto.
Qed.
Lemma settles_and {r s P Q} :
  Settles r P -> (P -> Settles s Q) ->
  Settles (fun n => optAnd (r n) (s n)) (P /\ Q).
Proof.
  intros ([] & k & run & hp) hq.
  - destruct (hq (proj1 hp eq_refl)) as (b & l & run' & he).
    exists b, (k+l). split.
    + intros n le. rewrite run by lia. apply run'. lia.
    + assert (p : P) by (apply hp; reflexivity). tauto.
  - exists false, k. split.
    + intros n le. rewrite run by assumption. reflexivity.
    + split; [discriminate|intros [p _]; tauto].
Qed.
Lemma settles_false {P : Prop} : ~ P -> Settles (fun _ => Some false) P.
Proof. intros h. exists false, 0. split; [reflexivity|split; [discriminate|tauto]]. Qed.
Lemma settles_true {P : Prop} : P -> Settles (fun _ => Some true) P.
Proof. intros h. exists true, 0. split; [reflexivity|tauto]. Qed.

Print Assumptions settles_and.
