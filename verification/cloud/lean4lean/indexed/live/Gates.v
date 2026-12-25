(** Registers are exact singleton expansion counts, newest first.
    A zero input represents the empty word. *)
From Stdlib Require Import List Arith Lia.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition total := fold_right Nat.add 0.
Inductive circuit (k:nat) : list nat -> Prop :=
| initial : circuit k [0]
| gate : forall t xs, circuit k t -> length xs<=k -> incl xs t ->
    circuit k (S (total xs)::t).

Definition fits k n (P:nat->Prop) :=
  exists t,circuit k t /\ length t<=S n /\ forall d,P d -> In d t.
