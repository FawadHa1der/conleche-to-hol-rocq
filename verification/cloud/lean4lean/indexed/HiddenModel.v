From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import SemanticModel.
From Joint Require Import SharedLevel AxisPrefixDetect.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Inductive machine : nat -> Type :=
| stop (b:bool) : machine 0
| query {n:nat} (xs:list nat) (next:nat -> machine n) : machine (S n).
Fixpoint run n (t:machine n) (v:VLevel) : bool :=
  match t with
  | stop b => b
  | query xs next => run (next (vlevel_eval xs v)) v
  end.
Definition solves U n (t:machine n) :=
  forall v, vlevel_wf U v -> depth v = 0 -> run t v = recognize U v.
Definition single U i (xs:list nat) :=
  0 < nth i xs 0 /\ forall j, j < U -> j <> i -> nth j xs 0 = 0.

Lemma unique U i j xs : i < U -> single U i xs -> single U j xs -> i = j.
Proof.
  intros le [pos _] [_ rest]. destruct (Nat.eq_dec i j);[assumption|].
  specialize (rest i le n). lia.
Qed.

Print Assumptions unique.
