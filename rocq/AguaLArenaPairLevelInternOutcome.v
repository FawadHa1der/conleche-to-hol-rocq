(** The four actual word-intern outcomes keep persistent-first lookup,
    scratch-open mode and the exact logical table insertion explicit. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaTable AguaLArenaWordAppend AguaLArenaGrowHash AguaLArenaColumnPackedRelation AguaLArenaPairFind.
Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaTable AguaLArenaWordAppend AguaLArenaGrowHash AguaLArenaColumnPackedRelation AguaLArenaPairFind.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPairLevelInternOutcome.
Definition PairLevelInternOutcome kind schema col pb sb key dd m on persistent scratch value mf :=
  (exists i,value=add pb i /\ find pairEq persistent key=Some (decode (makeHandle schema (W 0) i)) /\ mf=m) \/
  (find pairEq persistent key=None /\ on=true /\ exists i,value=add sb i /\
    find pairEq scratch key=Some (decode (makeHandle schema (W 1) i)) /\ mf=m) \/
  (find pairEq persistent key=None /\ on=false /\ value=add pb (count schema m (W 0)) /\
    PackedColumnStore word kind schema col (W 0) (fun x=>x) fnvPair mf on
      (push pairEq persistent key dd (decode (makeHandle schema (W 0) (count schema m (W 0))))) scratch) \/
  (find pairEq persistent key=None /\ on=true /\ find pairEq scratch key=None /\ value=add sb (count schema m (W 1)) /\
    PackedColumnStore word kind schema col (W 0) (fun x=>x) fnvPair mf on persistent
      (push pairEq scratch key dd (decode (makeHandle schema (W 1) (count schema m (W 1)))))).
End AguaLArenaPairLevelInternOutcome.
