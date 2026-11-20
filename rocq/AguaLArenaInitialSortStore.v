(** Checked physical constructor capacities establish the empty sort metadata
    store; no externally supplied record/column invariant is required. *)
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchemas AguaLArenaTable
 AguaLArenaColumns AguaLArenaInitialStorage AguaLArenaExprGraph AguaLArenaSortStoreFrames
 AguaLAbiInitialHeap AguaLCapacity AguaLCapacityStage AguaLPresizeTables.
Import X64Words AguaL AguaLArenaHandle AguaLArenaSchemas AguaLArenaTable
 AguaLArenaColumns AguaLArenaInitialStorage AguaLArenaExprGraph AguaLArenaSortStoreFrames
 AguaLAbiInitialHeap AguaLCapacity AguaLCapacityStage AguaLPresizeTables.
Unset Implicit Arguments.
Module AguaLArenaInitialSortStore.
Theorem empty_sort_store m:EmptyConstructorStores m->SortStore emptyExprGraph m.
Proof. intro Stores;split;[exact(Stores CSort _ _ _ _ _ _)|split;apply column_empty]. Qed.
Theorem presized_sort_store slots input pins size mode value byteArray:
 ConstructorSlots slots->CapacitiesN slots(setGlobal(loadHeap input pins size)mode value)->
 SortStore emptyExprGraph(presizeTablesMem(setGlobal(loadHeap input pins size)mode value)byteArray 5 28 30).
Proof. intros Slots Caps;apply empty_sort_store,presized_constructor_stores with(slots:=slots);assumption. Qed.
End AguaLArenaInitialSortStore.
Print Assumptions AguaLArenaInitialSortStore.presized_sort_store.
