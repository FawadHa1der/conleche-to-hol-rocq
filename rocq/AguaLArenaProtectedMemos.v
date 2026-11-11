(** Checked constructor write effects preserve every empty walk memo, including
    stamps, region geometry, collision uniqueness and probe reachability. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaMemoLayout AguaLArenaMemoRelation AguaLArenaInitialMemos AguaLArenaProtectedMemory
  AguaLArenaProtectedObservations.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaMemoLayout AguaLArenaMemoRelation AguaLArenaInitialMemos AguaLArenaProtectedMemory
  AguaLArenaProtectedObservations.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaProtectedMemos.
Lemma constructor_memo_array c s : In s walkMemos ->
  memoArray s<>recordArray (constructorSchema c) /\ memoArray s<>slotArray (constructorSchema c) /\ memoArray s<>1%nat.
Proof.
  intros [<-|[<-|[<-|[<-|No]]]]; try contradiction; destruct c;
    cbn [memoArray constructorSchema recordArray slotArray]; intuition discriminate.
Qed.
Lemma constructor_memo_counter c s : In s walkMemos ->
  memoControl s<>countAddress (constructorSchema c) /\ memoControl s<>add (countAddress (constructorSchema c)) (W 1).
Proof.
  intros [<-|[<-|[<-|[<-|No]]]]; try contradiction; destruct c;
    split; intro Same; apply (f_equal U) in Same; vm_compute in Same; discriminate.
Qed.
Definition MemoFrame s m m' := words m' (tier0 (memoArray s))=words m (tier0 (memoArray s)) /\
  readWord m' (tier0 1) (memoControl s)=readWord m (tier0 1) (memoControl s) /\
  List.length (words m' (tier0 1))=List.length (words m (tier0 1)).
Theorem protected_memo_frame c s m m' : In s walkMemos -> ConstructorFrame c m m' -> MemoFrame s m m'.
Proof.
  intros Member Frame; destruct (constructor_memo_array c s Member) as [R [S C]];
    destruct (constructor_memo_counter c s Member) as [C0 C1].
  split.
  - apply (frame_arrays _ _ _ _ _ Frame); cbn [tier0 arr]; try assumption.
    intro Same; apply (f_equal arr) in Same; exact (C Same).
  - split; [apply (frame_control _ _ _ _ _ Frame); assumption|apply (frame_sizes _ _ _ _ _ Frame)].
Qed.
Local Opaque U W add mul.
Theorem memo_frame_header s m m' : MemoFrame s m m' ->
  memoStamp s m'=memoStamp s m /\ memoBase s m'=memoBase s m /\ memoCount s m'=memoCount s m /\ memoSlots s m'=memoSlots s m.
Proof.
  intros [Array [Control Size]]; unfold memoBase,memoCount,memoSlots,memoStamp.
  rewrite Control; unfold readWord,len64; rewrite Array; repeat split; reflexivity.
Qed.
Theorem memo_frame_entries s m m' : MemoFrame s m m' -> forall j,
  memoSlotStamp s m' j=memoSlotStamp s m j /\ memoKey1 s m' j=memoKey1 s m j /\
  memoKey2 s m' j=memoKey2 s m j /\ memoValue s m' j=memoValue s m j.
Proof.
  intros [Array Rest] j; unfold memoSlotStamp,memoKey1,memoKey2,memoValue,readWord;
    rewrite Array; repeat split; reflexivity.
Qed.
Theorem memo_frame_region s m m' : MemoFrame s m m' -> MemoRegionOK s m -> MemoRegionOK s m'.
Proof.
  intro Frame; destruct (memo_frame_header s m m' Frame) as [Stamp [Base [Count Slots]]].
  unfold MemoRegionOK; rewrite Stamp,Base,Count,Slots.
  assert (Entries:forall j,memoSlotStamp s m' j=memoSlotStamp s m j) by (intro; exact (proj1 (memo_frame_entries s m m' Frame j))).
  setoid_rewrite Entries; unfold readWord; rewrite (proj1 Frame); trivial.
Qed.
Theorem memo_frame_empty K V s codec VR m m' : MemoFrame s m m' ->
  MemoRelation K V s codec VR m (fun _=>None) -> MemoRelation K V s codec VR m' (fun _=>None).
Proof.
  intros Frame [Room [Stamp [Region [At [Unique Reach]]]]].
  destruct (memo_frame_header s m m' Frame) as [StampEq [Base [Count Slots]]].
  unfold MemoRelation; split; [rewrite (proj2 (proj2 Frame)); exact Room|].
  split; [rewrite StampEq; exact Stamp|].
  split; [apply memo_frame_region with (m:=m); assumption|].
  unfold MemoAt; rewrite StampEq,Base,Count; split.
  - intros j In Live NotTomb; destruct (memo_frame_entries s m m' Frame j) as [S [K1 [K2 Val]]].
    rewrite S in Live; rewrite K1 in NotTomb.
    destruct (At j In Live NotTomb) as [_ [v [Impossible _]]]; discriminate.
  - split.
    + intros j j' In In' Live Live' NotTomb Same1 Same2.
      destruct (memo_frame_entries s m m' Frame j) as [S [K1 [K2 Val]]].
      destruct (memo_frame_entries s m m' Frame j') as [S' [K1' [K2' Val']]].
      rewrite S in Live; rewrite S' in Live'; rewrite K1 in NotTomb;
        rewrite K1,K1' in Same1; rewrite K2,K2' in Same2.
      exact (Unique j j' In In' Live Live' NotTomb Same1 Same2).
    + discriminate.
Qed.
Theorem protected_empty_walk_memos c m m' : ConstructorFrame c m m' -> EmptyWalkMemos m -> EmptyWalkMemos m'.
Proof.
  intros Frame Memos s Member K V codec VR; apply memo_frame_empty with (m:=m).
  - apply protected_memo_frame with (c:=c); assumption.
  - apply Memos; exact Member.
Qed.
Print Assumptions protected_empty_walk_memos.
End AguaLArenaProtectedMemos.
