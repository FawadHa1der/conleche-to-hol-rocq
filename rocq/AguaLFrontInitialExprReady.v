(** The actual loaded/presized heap establishes the expression arena and ID
    invariants from checked capacities, with no assumed row correspondence. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaMemoLayout
 AguaLArenaGrowHash AguaLArenaWordAppend AguaLArenaInitialStorage AguaLArenaInitialExprs AguaLArenaExprGraph
 AguaLFrontSourceIds AguaLFrontInitialTables AguaLFrontExprReady AguaLAbiInitialHeap AguaLCapacity AguaLCapacityStage AguaLPresizeTables.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaMemoLayout
 AguaLArenaGrowHash AguaLArenaWordAppend AguaLArenaInitialStorage AguaLArenaInitialExprs AguaLArenaExprGraph
 AguaLFrontSourceIds AguaLFrontInitialTables AguaLFrontExprReady AguaLAbiInitialHeap AguaLCapacity AguaLCapacityStage AguaLPresizeTables.
Unset Implicit Arguments.
Module AguaLFrontInitialExprReady.
Theorem empty_expr_ready m:EmptyConstructorStores m->FrontSourceTable 66(W 72)(MemoSchema 74(W 68))m[]->
 ExprReady emptyExprGraph[]m.
Proof.
 intros Stores Table;split;[apply empty_expr_observed;exact Stores|];split;[apply(Stores CBVar)|exact Table].
Qed.
Theorem presized_expr_ready slots input pins size mode value byteArray:
 ConstructorSlots slots->In(CapacitySlot(tier0 66)false)slots->
 CapacitiesN slots(setGlobal(loadHeap input pins size)mode value)->
 ExprReady emptyExprGraph[](presizeTablesMem(setGlobal(loadHeap input pins size)mode value)byteArray 5 28 30).
Proof.
 intros Slots Member Caps;apply empty_expr_ready.
 - apply presized_constructor_stores with(slots:=slots);assumption.
 - apply presized_front_table with(slots:=slots);try assumption;vm_compute;intuition discriminate.
Qed.
End AguaLFrontInitialExprReady.
Print Assumptions AguaLFrontInitialExprReady.presized_expr_ready.
