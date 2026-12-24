(** Put the explicit strategy and the adversary in the same
    deterministic decision-tree model. Dummy queries allow early stop. *)
From Stdlib Require Import List Bool Arith Lia.
From LeanPort Require Import SemanticModel.
From Joint Require Import AdaptiveSupport AdaptiveTests AdaptiveThree
  AdaptiveThreeTree AdaptiveLower.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Fixpoint constant n b : machine n :=
  match n with 0 => done b | S k => step [] (fun _ => constant k b) end.
Fixpoint compile n p : machine n :=
  match n with
  | 0 => done true
  | S k => match p with
    | stop => constant (S k) true
    | AdaptiveThreeTree.ask i tail =>
      step (nth i points []) (fun '(x,y,z) =>
        if (x =? y) && (x =? z) then compile k (tail x) else constant k false)
    end
  end.

Lemma ignore n b input : ask (constant n b) input = b.
Proof. induction n;auto. Qed.

Lemma simulate n p input : ask (compile n p) input = verify n p input.
Proof.
  revert p. induction n as [|n ih];intros [|i tail];try reflexivity.
  - exact (ignore (S n) true input).
  - cbn [compile ask verify]. destruct (input (nth i points [])) as [[x y] z].
    destruct ((x =? y) && (x =? z));[apply ih|apply ignore].
Qed.

Definition solves n (t:machine n) :=
  forall u v w, admitted 3 u -> admitted 3 v -> admitted 3 w ->
    (ask t (row u v w) = true <-> vlevel_equiv u v /\ vlevel_equiv u w).

Lemma extend n m : n <= m -> forall t:machine n,
  exists s:machine m, forall input, ask s input = ask t input.
Proof.
  induction 1 as [|m le ih];intro t;[exists t;auto|].
  destruct (ih t) as [s ok]. exists (step [] (fun _ => s)). exact ok.
Qed.

Theorem optimum n : (exists t:machine n, solves t) <-> 5 <= n.
Proof.
  split.
  - intros [t ok]. destruct (Nat.le_gt_cases n 4) as [le|gt];[|lia].
    destruct (extend le t) as [s eq]. exfalso. apply (@lower s).
    intros u v w a b c. rewrite eq. exact (ok u v w a b c).
  - intro le. destruct (extend le (compile 5 root)) as [s eq]. exists s.
    intros u v w a b c. rewrite eq,simulate. exact (AdaptiveThreeTree.correct a b c).
Qed.

Print Assumptions ignore.
Print Assumptions simulate.
Print Assumptions extend.
Print Assumptions optimum.
