(** An addition circuit, newest register first. The unit input costs
    no row. A register can be reused, including twice at a single gate. *)
From Stdlib Require Import List Arith Lia.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Inductive chain : list nat -> Prop :=
| root : chain [1]
| next : forall (t:list nat) u v, chain t -> In u t -> In v t -> chain ((u+v)::t).

Definition fits (n d:nat) := exists t,chain t /\ length t<=S n /\ In (S d) t.
