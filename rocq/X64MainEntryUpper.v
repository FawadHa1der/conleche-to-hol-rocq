(** The pushed main return word and six saved words are above
    all startup stores. Install them before fallback, and keep their
    values through the actual region loop and CALL. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64SetupStoreBytes X64CallHoare
  X64ELFMapping X64MainReturnFrame X64MainLoopRun X64MainReadNop
  X64MainReadBytes X64MainGrowWitness X64MainRegionCall X64MainRegionInput
  X64MainJointFrame X64MainJointEnd X64MainRegionFrame X64MainEntryMemory
  X64MainBufferedABI X64MainStreamUpper AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLBufferCall AguaLELFTailImage AguaLELFCallerStack.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64SetupStoreBytes X64CallHoare
  X64ELFMapping X64MainReturnFrame X64MainLoopRun X64MainReadNop
  X64MainReadBytes X64MainGrowWitness X64MainRegionCall X64MainRegionInput
  X64MainJointFrame X64MainJointEnd X64MainRegionFrame X64MainEntryMemory
  X64MainBufferedABI X64MainStreamUpper AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLBufferCall AguaLELFTailImage AguaLELFCallerStack.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64MainEntryUpper.

Definition CallerWords sp rs target m :=
  BytesAt m (address (sp+336)) (savedWords rs) /\ Incoming sp m target.

Definition saveCaller sp rs target d :=
  framed sp (savedWords rs) (setMem d (store 8 (dmem d) (address (sp+384)) (U target))).

Local Opaque W U load store install readExecute allocSize allocBase inputAddr.

Theorem save_caller sp rs target d :
  StackTop sp -> CallerWords sp rs target (dmem (saveCaller sp rs target d)).
Proof.
  unfold StackTop. intro Top. unfold saveCaller,framed,CallerWords,Incoming.
  cbn [setMem dmem]. split.
  - intros i v Cell. rewrite address_offset.
    assert (Bound : (i < List.length (savedWords rs))%nat).
    { apply nth_error_Some. rewrite Cell. discriminate. }
    rewrite saved_size in Bound. apply buffer_byte; [lia|exact Cell].
  - rewrite <- (@load_store_word (dmem d) (address (sp+384)) target).
    apply load_ext. intros i I. rewrite address_offset.
    apply buffer_outside; [lia|right; rewrite saved_size; lia].
Qed.

Lemma move_words sp rs target (m n : memory) :
  CallerWords sp rs target m ->
  (forall x, Upper sp x -> n (address x) = m (address x)) ->
  CallerWords sp rs target n.
Proof.
  intros [Bytes Read] Frame. split.
  - intros i v Cell. specialize (Bytes i v Cell).
    assert (Bound : (i < List.length (savedWords rs))%nat).
    { apply nth_error_Some. rewrite Cell. discriminate. }
    rewrite saved_size in Bound. rewrite address_offset in Bytes |- *.
    rewrite Frame by (unfold Upper; lia). exact Bytes.
  - unfold Incoming in *. rewrite <- Read. apply load_ext. intros i I.
    rewrite address_offset. apply Frame. unfold Upper. lia.
Qed.

Lemma prepared_upper f text b value sp mode input old :
  CheckerFile f text -> Reserve b sp input -> StackTop sp ->
  forall x, Upper sp x ->
    preparedMemory f b value sp mode input old (address x) = old (address x).
Proof.
  intros Binary Room Top x Range.
  destruct (bounds _ _ _ Room) as (Arena & Fit & Space).
  unfold preparedMemory,seed. repeat rewrite (upper_store sp) by (try assumption; lia).
  unfold StackTop in Top. unfold Upper in Range.
  unfold origin. rewrite (installed_outside _ _ _ _ _ _ Binary) by
    (right; rewrite address_value by lia; lia).
  unfold background,blank. rewrite address_value by lia. rewrite Nat2Z.id. cbv zeta.
  rewrite (proj2 (Nat.ltb_ge x (allocBase b input+allocSize)) ltac:(lia)),
    (proj2 (Nat.ltb_ge x (sp+8)) ltac:(lia)).
  now rewrite !Bool.andb_false_r.
Qed.

Lemma region_upper f b sp mode input closed pc bits base entry :
  StackRoom b sp -> StackTop sp -> RegionCode f ->
  RegionPath (jointMap b sp (amount input)) (redirect b)
    f b sp mode (arena b) input closed pc bits base entry ->
  forall x, Upper sp x -> dmem entry (address x) = dmem closed (address x).
Proof.
  intros Stack Top File Trace x Range.
  unfold RegionPath in Trace. cbn zeta in Trace.
  destruct Trace as (req & reply & q & d & first & final & rest &
    _ & Args & Stores & [_ Event] & Frame & _ & Ret & Start & _ & _ &
    (_ & _ & _ & Same) & (_ & _ & Push) & _).
  pose proof (drive_store _ _ _ _ _ _ _ _ _ _ Stack File Args Frame Ret) as Write.
  pose proof (f_equal (fun s => dmem (machine s)) Event) as Reply.
  change (dmem reply = ensure (dmem req) (sp+8)) in Reply.
  destruct Start as (_ & [_ [Pos _]] & _).
  assert (Saved : dmem final (address x) = dmem d (address x)).
  { apply Same. rewrite Pos. intros i I. rewrite address_offset.
    intro E. apply (f_equal U) in E. unfold StackTop in Top. unfold Upper in Range.
    rewrite !address_value in E by lia. lia. }
  rewrite Push, (upper_store sp sp x _ _ Top Range ltac:(lia)), Saved, Write.
  rewrite (upper_store sp (sp+8)%nat x _ _ Top Range ltac:(lia)), Reply.
  rewrite (upper_ensure sp (sp+8)%nat x _ Top Range ltac:(lia)), Stores.
  unfold regionStores. repeat rewrite (upper_store sp) by (try assumption; lia). reflexivity.
Qed.

End X64MainEntryUpper.
Print Assumptions X64MainEntryUpper.save_caller X64MainEntryUpper.region_upper.
