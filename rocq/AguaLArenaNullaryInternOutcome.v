(** Observable con-ron nullary intern protocol outcomes: persistent hit,
    scratch hit, persistent insertion, or scratch insertion. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaTable AguaLArenaNullaryAppend.
Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaTable AguaLArenaNullaryAppend.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNullaryInternOutcome.
Definition NullaryInternOutcome A D kind schema (key:A) dd m on persistent scratch value m' :=
  (exists i,value=add (W 0) i /\ find (fun _ _=>true) persistent key=Some (decode (makeHandle schema (W 0) i)) /\ m'=m) \/
  (find (fun _ _=>true) persistent key=None /\ on=true /\ exists i,value=add (W 2147483648) i /\
    find (fun _ _=>true) scratch key=Some (decode (makeHandle schema (W 1) i)) /\ m'=m) \/
  (find (fun _ _=>true) persistent key=None /\ on=false /\ value=W 0 /\
    NullaryStore A D kind schema m' on
      (push (fun _ _=>true) persistent key dd (decode (makeHandle schema (W 0) (W 0)))) scratch) \/
  (find (fun _ _=>true) persistent key=None /\ on=true /\ find (fun _ _=>true) scratch key=None /\ value=W 2147483648 /\
    NullaryStore A D kind schema m' on persistent
      (push (fun _ _=>true) scratch key dd (decode (makeHandle schema (W 1) (W 0))))).
End AguaLArenaNullaryInternOutcome.
