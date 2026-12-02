(** The two hoist tables begin as full empty-map relations in the actual
    presized loader heap. Their array capacities remain arbitrary. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout AguaLArenaMemoRelation
 AguaLAbiInitialHeap AguaLCapacity AguaLCapacityStage AguaLPresizeTables AguaLPresizeFrame AguaLArenaInitialStore.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout AguaLArenaMemoRelation
 AguaLAbiInitialHeap AguaLCapacity AguaLCapacityStage AguaLPresizeTables AguaLPresizeFrame AguaLArenaInitialStore.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistInitialMemos.
Definition hoistMemos := [MemoSchema 75 (W 73);MemoSchema 76 (W 75)].
Definition EmptyHoistMemos m := forall s,In s hoistMemos -> forall K V codec VR,
 MemoRelation K V s codec VR m (fun _=>None).
Lemma hoist_memo_room s : In s hoistMemos -> U(memoControl s)+2<=256.
Proof. intros[<-|[<-|No]];try contradiction;vm_compute;intuition discriminate. Qed.
Lemma hoist_memo_outside s : In s hoistMemos -> ~In(tier0(memoArray s))[tier0 5;tier0 28;tier0 30].
Proof. intros[<-|[<-|No]];try contradiction;cbn;intros[Eq|[Eq|[Eq|No]]];discriminate||contradiction. Qed.
Theorem presized_hoist_memos slots input pins size mode value byteArray:
 CapacitiesN slots(setGlobal(loadHeap input pins size)mode value)->
 EmptyHoistMemos(presizeTablesMem(setGlobal(loadHeap input pins size)mode value)byteArray 5 28 30).
Proof.
 intros[_[Ctl _]]s Member K V codec VR;apply memo_relation_zero.
 - rewrite(header_sizes(presize_tables_header_frame(setGlobal(loadHeap input pins size)mode value)byteArray 5 28 30)).
   pose proof(hoist_memo_room s Member);lia.
 - intro x;apply presized_read_untouched,control_outside;discriminate.
 - intro x;apply presized_read_untouched,hoist_memo_outside;exact Member.
Qed.
End AguaLHoistInitialMemos.
Print Assumptions AguaLHoistInitialMemos.presized_hoist_memos.
