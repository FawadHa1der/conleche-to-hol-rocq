(** The four actual word-intern outcomes keep persistent-first lookup,
    scratch-open mode and the exact logical table insertion explicit. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaTable AguaLArenaWordAppend AguaLArenaGrowHash.
Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaTable AguaLArenaWordAppend AguaLArenaGrowHash.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaWordInternOutcome.
Definition WordInternOutcome D kind schema pb sb key dd m on persistent scratch value mf :=
  (exists i,value=add pb i /\ find eqb persistent key=Some (decode (makeHandle schema (W 0) i)) /\ mf=m) \/
  (find eqb persistent key=None /\ on=true /\ exists i,value=add sb i /\
    find eqb scratch key=Some (decode (makeHandle schema (W 1) i)) /\ mf=m) \/
  (find eqb persistent key=None /\ on=false /\ value=add pb (count schema m (W 0)) /\
    WordStore D kind schema fnvWord mf on
      (push eqb persistent key dd (decode (makeHandle schema (W 0) (count schema m (W 0))))) scratch) \/
  (find eqb persistent key=None /\ on=true /\ find eqb scratch key=None /\ value=add sb (count schema m (W 1)) /\
    WordStore D kind schema fnvWord mf on persistent
      (push eqb scratch key dd (decode (makeHandle schema (W 1) (count schema m (W 1)))))).
End AguaLArenaWordInternOutcome.
