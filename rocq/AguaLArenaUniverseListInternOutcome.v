(** The four actual universe-list intern outcomes keep persistent-first lookup,
    scratch-open mode and the exact logical table insertion explicit. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaTable AguaLArenaUniverseListRecord AguaLArenaUniverseListColumnStore AguaLArenaSchemas.
Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaTable AguaLArenaUniverseListRecord AguaLArenaUniverseListColumnStore AguaLArenaSchemas.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaUniverseListInternOutcome.
Definition UniverseListInternOutcome pb sb key dd m on persistent scratch value mf :=
  (exists i,value=add pb i /\ find universeListEq persistent key=Some (decode (makeHandle(constructorSchema CLevels) (W 0) i)) /\ mf=m) \/
  (find universeListEq persistent key=None /\ on=true /\ exists i,value=add sb i /\
    find universeListEq scratch key=Some (decode (makeHandle(constructorSchema CLevels) (W 1) i)) /\ mf=m) \/
  (find universeListEq persistent key=None /\ on=false /\ value=add pb (count(constructorSchema CLevels) m (W 0)) /\
    UniverseListColumns mf on
      (push universeListEq persistent key dd (decode (makeHandle(constructorSchema CLevels) (W 0) (count(constructorSchema CLevels) m (W 0))))) scratch) \/
  (find universeListEq persistent key=None /\ on=true /\ find universeListEq scratch key=None /\ value=add sb (count(constructorSchema CLevels) m (W 1)) /\
    UniverseListColumns mf on persistent
      (push universeListEq scratch key dd (decode (makeHandle(constructorSchema CLevels) (W 1) (count(constructorSchema CLevels) m (W 1)))))).
End AguaLArenaUniverseListInternOutcome.
