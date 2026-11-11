(** The four actual packed-pair outcomes retain conditional persistent lookup,
    scratch-open mode and the exact logical table insertion explicit. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaTable AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPairContracts AguaLArenaPackedInternCode AguaLArenaGrowHash.
Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaTable AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPairContracts AguaLArenaPackedInternCode AguaLArenaGrowHash.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPackedInternOutcome.
Definition packedChoice D kind (on:bool) (persistent:table (word*word) (handle kind) D) key :=
  if eqb (if on then packedSkip (fst key) (snd key) else W 0) (W 0) then find pairEq persistent key else None.
Definition PackedInternOutcome D kind schema pb sb key dd m on persistent scratch value mf :=
  (exists i,value=add pb i /\ packedChoice D kind on persistent key=Some (decode (makeHandle schema (W 0) i)) /\ mf=m) \/
  (packedChoice D kind on persistent key=None /\ on=true /\ exists i,value=add sb i /\
    find pairEq scratch key=Some (decode (makeHandle schema (W 1) i)) /\ mf=m) \/
  (packedChoice D kind on persistent key=None /\ on=false /\ value=add pb (count schema m (W 0)) /\
    PairStore D kind schema (packedFieldLow schema) (packedFieldHigh schema) fnvPair mf on
      (push pairEq persistent key dd (decode (makeHandle schema (W 0) (count schema m (W 0))))) scratch) \/
  (packedChoice D kind on persistent key=None /\ on=true /\ find pairEq scratch key=None /\ value=add sb (count schema m (W 1)) /\
    PairStore D kind schema (packedFieldLow schema) (packedFieldHigh schema) fnvPair mf on persistent
      (push pairEq scratch key dd (decode (makeHandle schema (W 1) (count schema m (W 1)))))).
End AguaLArenaPackedInternOutcome.
