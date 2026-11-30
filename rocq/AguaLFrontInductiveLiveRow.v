(** Inductive history additionally retains ownership of the published pointer
    table, so every pointer cell can be transported across later allocations. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontDeclPushGeometry AguaLFrontInductivePermanentOwnership AguaLFrontInductiveRowMeaning.
Import X64Words AguaL AguaLArenaMemory AguaLFrontDeclPushGeometry AguaLFrontInductivePermanentOwnership AguaLFrontInductiveRowMeaning.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveLiveRow.
Definition LivePermanentIndRow levels m row lower infos params:=
 PermanentIndRow levels m row lower infos params/\
 PermanentOwned m(readWord m(tier0 67)(declField row 2))(readWord m(tier0 67)(declField row 3)).
End AguaLFrontInductiveLiveRow.
