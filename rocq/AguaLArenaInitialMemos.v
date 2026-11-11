(** The four actual walk memo schemas and their full empty-map relation
    after presizing; no condition on their allocated array length is added. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout AguaLArenaMemoRelation
  AguaLAbiInitialHeap AguaLCapacity AguaLCapacityStage AguaLPresizeTables AguaLPresizeFrame AguaLArenaInitialStore.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout AguaLArenaMemoRelation
  AguaLAbiInitialHeap AguaLCapacity AguaLCapacityStage AguaLPresizeTables AguaLPresizeFrame AguaLArenaInitialStore.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaInitialMemos.
Definition walkMemos := [MemoSchema 24 (W 24);MemoSchema 41 (W 42);MemoSchema 47 (W 44);MemoSchema 48 (W 46)].
Definition EmptyWalkMemos m := forall s,In s walkMemos -> forall K V codec VR,
  MemoRelation K V s codec VR m (fun _=>None).
Lemma walk_memo_room s : In s walkMemos -> U (memoControl s)+2<=256.
Proof. intros [<-|[<-|[<-|[<-|No]]]]; try contradiction; vm_compute; intuition discriminate. Qed.
Lemma walk_memo_outside s : In s walkMemos -> ~In (tier0 (memoArray s)) [tier0 5;tier0 28;tier0 30].
Proof. intros [<-|[<-|[<-|[<-|No]]]]; try contradiction; cbn; intros [Eq|[Eq|[Eq|No]]]; discriminate || contradiction. Qed.
Theorem presized_walk_memos slots input pins size mode value byteArray :
  CapacitiesN slots (setGlobal (loadHeap input pins size) mode value) ->
  EmptyWalkMemos (presizeTablesMem (setGlobal (loadHeap input pins size) mode value) byteArray 5 28 30).
Proof.
  intros [_ [Ctl _]] s Member K V codec VR; apply memo_relation_zero.
  - rewrite (header_sizes (presize_tables_header_frame (setGlobal (loadHeap input pins size) mode value) byteArray 5 28 30)).
    pose proof (walk_memo_room s Member); lia.
  - intro x; apply presized_read_untouched,control_outside; discriminate.
  - intro x; apply presized_read_untouched,walk_memo_outside; exact Member.
Qed.
Print Assumptions presized_walk_memos.
End AguaLArenaInitialMemos.
