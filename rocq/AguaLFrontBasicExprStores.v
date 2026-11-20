(** Simultaneous complete stores for the five currently connected expression
    constructors. This invariant supports mixed source expression lines. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaGrowHash AguaLArenaWordAppend AguaLArenaPairFields AguaLArenaPairContracts AguaLArenaExprGraph
 AguaLArenaExprPackedUpdate AguaLArenaSortStoreFrames.
Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaGrowHash AguaLArenaWordAppend AguaLArenaPairFields AguaLArenaPairContracts AguaLArenaExprGraph
 AguaLArenaExprPackedUpdate AguaLArenaSortStoreFrames.
Unset Implicit Arguments.
Module AguaLFrontBasicExprStores.
Definition PackedExprStore k graph m:=PairStore word ExprKind(constructorSchema(packedExprConstructor k))
 (packedFieldLow(constructorSchema(packedExprConstructor k)))(packedFieldHigh(constructorSchema(packedExprConstructor k)))fnvPair
 m(exprScratchOpen graph)(packedExprRows k(persistentExprs graph))(packedExprRows k(scratchExprs graph)).
Definition BvarExprStore graph m:=WordStore word ExprKind(constructorSchema CBVar)fnvWord m(exprScratchOpen graph)
 (bvarRows(persistentExprs graph))(bvarRows(scratchExprs graph)).
Record BasicExprStores graph m:Prop:={
 basic_bvars:BvarExprStore graph m;
 basic_sorts:SortStore graph m;
 basic_packed:forall k,PackedExprStore k graph m
}.
End AguaLFrontBasicExprStores.
