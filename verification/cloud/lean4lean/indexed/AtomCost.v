(** A source computation predicting the first decisive fuel and
    the exact answer, including which rejection is reported first.
    Internally we count fuel after entering the checker once. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy
  SemanticModel DeclarativeTyping TypingLemmas EnvDeclTheory.
From Joint Require Import BodyChecks SwitchKey ArrowReader ShapeBase DLeafAlgebra
  DLeafSimple DLeafDecide DLeafMachine Arrows.
From Joint Require ShapeCompare ShapeCrossMiss ShapeFrontSort MotiveUnder CrossBase.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import AtomView.
From Joint Require AtomMiss.
From Joint Require AtomCompare.

Inductive verdict := returns (a:Arrows.tree) | fails (e:reject_reason).
Definition sample := (nat*verdict)%type.

Definition bind_cost a (b:sample) : sample :=
  (Nat.max 1 (fst b),match snd b with
    | returns x => returns (arr a x)
    | fails e => fails e
    end).

Section Labels.
Variable bit : nat -> bool.
Definition supplied a b (x:sample) : sample :=
  match snd x with
  | fails e => (Nat.max 1 (fst x), fails e)
  | returns t =>
    (Nat.max 1 (Nat.max (fst x) (AtomCompare.bill bit a t)),
     if AtomCompare.same bit a t then returns b else fails TypeMismatch)
  end.

Definition apply_cost (f x:sample) : sample :=
  match snd f with
  | fails e => f
  | returns (leaf _) => (Nat.max (fst f) 2,fails ExpectedPi)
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

Definition meaning (s:sample) :=
  match snd s with returns a => Some (classify bit a) | fails _ => None end.

Theorem source G t : meaning (analyze G t) = DLeafDecide.synth bit G t.
Proof.
  revert G. induction t as [i|a b ih|f jf x jx];intros G;cbn [analyze DLeafDecide.synth].
  - destruct (nth_error G i);reflexivity.
  - rewrite <-ih. destruct (analyze (a::G) b) as [n [x|e]];reflexivity.
  - rewrite <-jf,<-jx.
    destruct (analyze G f) as [m [[i|a b]|e]];try reflexivity.
    destruct (analyze G x) as [n [c|e]];[|reflexivity].
    cbn [apply_cost supplied meaning fst snd classify].
    destruct (DLeafDecide.eq_formula (classify bit a) (classify bit c)) as [same|diff].
    + apply AtomCompare.agrees in same. now rewrite same.
    + destruct (AtomCompare.same bit a c) eqn:eq;[apply AtomCompare.agrees in eq;contradiction|reflexivity].
Qed.

Definition outcome (v:verdict) : result expr :=
  match v with returns a => Accept (paint bit a) | fails e => Reject e end.
Definition answer n (s:sample) :=
  if fst s <=? n then outcome (snd s) else Decline OutOfFuel.

Fixpoint context_of (G:list Arrows.tree) :=
  match G with
  | [] => empty_context
  | a::xs => push_binding (context_of xs) (paint bit a) None
  end.

Lemma lookup G i : nth_error (bound_context (context_of G)) i =
  option_map (fun a => Build_binding (paint bit a) None) (nth_error G i).
Proof.
  revert i. induction G as [|a G ih];intros [|i];try reflexivity. apply ih.
Qed.

End Labels.

Print Assumptions source.
Print Assumptions lookup.
