(** Defined expression decoding with concrete finite name, level and list
    readers. The universe-list interface is instantiated by real memory. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import Syntax X64Words AguaLArenaNameStores AguaLArenaNameMemorySyntax AguaLArenaLevelSyntax
 AguaLArenaLevelFuelExtension AguaLArenaUniverseListSyntax AguaLArenaUniverseListFuelExtension
 AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprDenotation AguaLArenaExprSyntax AguaLArenaExprMemoryReadback.
Import X64Words AguaLArenaNameStores AguaLArenaNameMemorySyntax AguaLArenaLevelSyntax
 AguaLArenaLevelFuelExtension AguaLArenaUniverseListSyntax AguaLArenaUniverseListFuelExtension
 AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprDenotation AguaLArenaExprSyntax AguaLArenaExprMemoryReadback.
Unset Implicit Arguments.
Module AguaLArenaFullExprMemory.
Definition denoteFullMemoryExpr levels m nf lf fuel h:=option_map exprToSyntax
 (denoteMemoryExpr Syntax.Name Syntax.Level(denoteMemorySyntaxName m nf)
  (denoteSyntaxLevel(denoteMemorySyntaxName m nf)levels lf)(denoteMemoryUniverseList levels m nf lf)m fuel h).
Theorem full_memory_const names levels m h nh lh name us nf lf:
 NameStores names m->physicalExprView m h=Some(NodeConst nh lh)->
 (exists nameFuel,denoteMemorySyntaxName m nameFuel nh=Some name)->
 denoteMemoryUniverseList levels m nf lf lh=Some us->
 exists commonNameFuel,denoteFullMemoryExpr levels m commonNameFuel lf 1 h=Some(Syntax.EConst name us).
Proof.
 intros Names View[nameFuel Name]Lists;exists(Nat.max nameFuel nf).
 pose proof(memory_name_fuel_frame names m m nameFuel(Nat.max nameFuel nf)Names Names(Nat.le_max_l _ _)nh name Name)as Name'.
 pose proof(memory_universe_list_mono names levels m nf lf(Nat.max nameFuel nf)lf Names(Nat.le_max_r _ _)(Nat.le_refl _)lh us Lists)as Lists'.
 unfold denoteFullMemoryExpr;cbn[denoteMemoryExpr];rewrite View,Name',Lists';reflexivity.
Qed.
End AguaLArenaFullExprMemory.
Print Assumptions AguaLArenaFullExprMemory.full_memory_const.
