(** Every source leaf translates to a product. Its domain is Prop,
    so even at a leaf the checker has to inspect the argument. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy
  SemanticModel DeclarativeTyping TypingLemmas EnvDeclTheory.
From Joint Require Import ShapeBase ArrowReader DLeafSimple DLeafAlgebra Arrows BottomWorld.
From Joint Require AtomView CrossBase AtomProof DLeafDecide BottomLevel.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import BottomView.
From Joint Require ShapeCrossMiss.
From Joint Require BottomCross BottomCompare.
From Joint Require Import AtomCost.

Definition supplied a b (x:sample) : sample :=
  match snd x with
  | fails e => (Nat.max 1 (fst x), fails e)
  | returns t =>
    (Nat.max 1 (Nat.max (fst x) (BottomCompare.bill a t)),
     if BottomCompare.same a t then returns b else fails TypeMismatch)
  end.

Definition forced (x:sample) : sample :=
  match snd x with
  | fails e => (Nat.max 1 (fst x),fails e)
  | returns _ => (Nat.max 4 (fst x),fails TypeMismatch)
  end.

Definition apply_cost (f x:sample) : sample :=
  match snd f with
  | fails e => f
  | returns (leaf _) => (Nat.max (fst f) (fst (forced x)),snd (forced x))
  | returns (arr a b) =>
    let y := supplied a b x in (Nat.max (fst f) (fst y),snd y)
  end.

Fixpoint analyze (G:list Arrows.tree) (t:tm Arrows.tree) : sample :=
  match t with
  | var i => (0,match nth_error G i with
                 | Some a => returns a | None => fails LooseBoundVariable end)
  | lam a b => bind_cost a (analyze (a::G) b)
  | app f x => apply_cost (analyze G f) (analyze G x)
  end.

Theorem source G t : meaning bit (analyze G t) = DLeafDecide.synth bit G t.
Proof.
  revert G. induction t as [i|a b ih|f jf x jx];intros G;cbn [analyze DLeafDecide.synth].
  - destruct (nth_error G i);reflexivity.
  - rewrite <-ih. destruct (analyze (a::G) b) as [n [x|e]];reflexivity.
  - rewrite <-jf,<-jx.
    destruct (analyze G f) as [m [[i|a b]|e]];try reflexivity.
    { destruct (analyze G x) as [n [c|e]];reflexivity. }
    destruct (analyze G x) as [n [c|e]];[|reflexivity].
    cbn [apply_cost supplied meaning fst snd classify].
    destruct (DLeafDecide.eq_formula (classify bit a) (classify bit c)) as [same|diff].
    + apply BottomCompare.agrees in same. now rewrite same.
    + destruct (BottomCompare.same a c) eqn:eq;[apply BottomCompare.agrees in eq;contradiction|reflexivity].
Qed.

Definition outcome (v:verdict) : result expr :=
  match v with returns a => Accept (paint a) | fails e => Reject e end.
Definition answer n (s:sample) :=
  if fst s <=? n then outcome (snd s) else Decline OutOfFuel.

Lemma lookup G i : nth_error (bound_context (ctx G)) i =
  option_map (fun a => Build_binding (paint a) None) (nth_error G i).
Proof.
  revert i. induction G as [|a G ih];intros [|i];try reflexivity. apply ih.
Qed.



Print Assumptions source.
Print Assumptions lookup.
