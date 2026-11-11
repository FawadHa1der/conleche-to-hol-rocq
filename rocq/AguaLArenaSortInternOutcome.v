(** The four actual one-word derived-column outcomes retain conditional persistent lookup,
    scratch-open mode and the exact logical table insertion explicit. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaTable AguaLArenaWordFind AguaLArenaWordInternCode AguaLArenaSortInternCode AguaLArenaGrowHash AguaLArenaColumnWordRelation.
Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaTable AguaLArenaWordFind AguaLArenaWordInternCode AguaLArenaSortInternCode AguaLArenaGrowHash AguaLArenaColumnWordRelation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaSortInternOutcome.
Definition sortChoice kind (on:bool) (persistent:table word (handle kind) word) key :=
  if eqb (if on then sortSkip key else W 0) (W 0) then find eqb persistent key else None.
Definition SortInternOutcome kind schema col pb sb key dd m on persistent scratch value mf :=
  (exists i,value=add pb i /\ sortChoice kind on persistent key=Some (decode (makeHandle schema (W 0) i)) /\ mf=m) \/
  (sortChoice kind on persistent key=None /\ on=true /\ exists i,value=add sb i /\
    find eqb scratch key=Some (decode (makeHandle schema (W 1) i)) /\ mf=m) \/
  (sortChoice kind on persistent key=None /\ on=false /\ value=add pb (count schema m (W 0)) /\
    WordColumnStore word kind schema col (W 0) (fun x=>x) fnvWord mf on
      (push eqb persistent key dd (decode (makeHandle schema (W 0) (count schema m (W 0))))) scratch) \/
  (sortChoice kind on persistent key=None /\ on=true /\ find eqb scratch key=None /\ value=add sb (count schema m (W 1)) /\
    WordColumnStore word kind schema col (W 0) (fun x=>x) fnvWord mf on persistent
      (push eqb scratch key dd (decode (makeHandle schema (W 1) (count schema m (W 1)))))).
End AguaLArenaSortInternOutcome.
