(** The push has a 27-word private stack frame. Its stores to arrays
    may touch only the persistent records, slots and control words.
    In particular the real return address remains readable. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Proofs X64Memory X64MemoryFrames
  X64Frames X64MemoryOwnership X64CompilerBin X64SetupStoreBytes
  X64CheckAPinStart X64PresizeFrame X64PresizeGroups X64PresizeReads
  X64RomNamesHead X64RomNameHead X64InternNanonBytes X64InternNanonHead
  X64NanonFindBytes AguaL AguaLTable AguaLTableFacts AguaLHeapView AguaLCompilerLeaf
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState
  AguaLPhysicalSeparation AguaLPhysicalMemoryFrame AguaLProtectedMemory
  AguaLStatementPost AguaLPhysicalFrame AguaLStackFrames AguaLStackOwnership
  AguaLCheckLoadedPresize AguaLCheckLoadedNanonFind X64NanonFindHead X64NanonResumeNumeric
  X64NanonPersistentCall X64NanonPushBytes X64NanonPushMemory
  AguaLPhysicalArrayRegions AguaLPhysicalRegions AguaLBceState
  AguaLAbiLayout AguaLAbiInitialHeap AguaLAbiBinaryValues AguaLPresizeFrame
  AguaLCheckLoadedCapacity AguaLCheckLoadedNanonPush AguaCheckerTable.
Import X64Words X64 X64Proofs X64Memory X64MemoryFrames
  X64Frames X64MemoryOwnership X64CompilerBin X64SetupStoreBytes
  X64CheckAPinStart X64PresizeFrame X64PresizeGroups X64PresizeReads
  X64RomNamesHead X64RomNameHead X64InternNanonBytes X64InternNanonHead
  X64NanonFindBytes AguaLTable AguaLTableFacts AguaLHeapView AguaLCompilerLeaf
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState
  AguaLPhysicalSeparation AguaLPhysicalMemoryFrame AguaLProtectedMemory
  AguaLStatementPost AguaLPhysicalFrame AguaLStackFrames AguaLStackOwnership
  AguaLCheckLoadedPresize AguaLCheckLoadedNanonFind X64NanonFindHead X64NanonResumeNumeric
  X64NanonPersistentCall X64NanonPushBytes X64NanonPushMemory
  AguaLPhysicalArrayRegions AguaLPhysicalRegions AguaLBceState
  AguaLAbiLayout AguaLAbiInitialHeap AguaLAbiBinaryValues AguaLPresizeFrame
  AguaLCheckLoadedCapacity AguaLCheckLoadedNanonPush.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64NanonPushFrame.

Definition Touched (a : nat) := a = 33%nat \/ a = 34%nat \/ a = 1%nat.
Definition ApartArrays G q :=
  forall a, Touched a -> ~ InArray G (pos64 (layoutTable G) (AguaL.tier0 a))
    (Z.to_nat (U q)).
Definition Outside G q := ~ InStack G (Z.to_nat (U q)) /\ ApartArrays G q.
Definition Placed b G := forall i, PushRange i -> Outside G (pushPC b i).
Definition Kept G origin d := forall q,
  (~ InStack G (Z.to_nat (U q)) \/ U (regs origin RSP) <= U q) ->
  ApartArrays G q -> dmem d q = dmem origin q.

Definition savedValue (j : nat) :=
  if Nat.eqb j 1 then W 7 else if Nat.eqb j 7 then W 2 else W 0.
Definition Saved d (n : nat) :=
  forall j, (j < n)%nat -> j <> 4%nat -> j <> 6%nat -> NameSlot d j (savedValue j).

Record Live b G m origin n d : Prop := {
  live_ok : LayoutOk G;
  live_table : layoutTable G = checkerTable;
  live_placed : Placed b G;
  live_mem : MemRel G m (dmem d);
  live_bounds : FrameBounds G d 27;
  live_space : Z.of_nat (stackLow G) + 216 <= U (regs origin RSP);
  live_sp : regs d RSP = sub (regs origin RSP) (W 216);
  live_base : U (regs d R15) = Z.of_nat (tableAddress G);
  live_tier : regs d RSI = W 0;
  live_fuel : regs d R14 = regs origin R14;
  live_vec : zmms d = zmms origin;
  live_keep : Kept G origin d;
  live_image : PushImage b (dmem d);
  live_saved : Saved d n;
  live_ret : NameSlot d 27 (internNanonOffset b 274)
}.

Lemma record_slot G : layoutTable G = checkerTable -> PresizeSlot G 33 2000 536.
Proof. intro Table. constructor; rewrite Table; vm_compute; reflexivity. Qed.

Lemma control_len : AguaLTable.len64 checkerTable (AguaL.tier0 1) = 2936.
Proof. vm_compute. reflexivity. Qed.
Local Opaque checkerTable presized load.

Lemma touched_dom G a : layoutTable G = checkerTable -> Touched a ->
  dom64 (layoutTable G) (AguaL.tier0 a) = true.
Proof.
  intros Table [-> | [-> | ->]].
  - exact (slot_dom _ _ _ _ (record_slot G Table)).
  - exact (slot_dom _ _ _ _ (probe_slot G Table)).
  - rewrite Table. exact (proj1 control_slot).
Qed.

Lemma live_same b G m origin n d t :
  Live b G m origin n d -> Unchanged d t -> regs t RSI = regs d RSI ->
  Live b G m origin n t.
Proof.
  intros [L Tab Place M B Space SP Base Tier Fuel Vec Keep Image Slots Ret] Same Mask.
  destruct Same as [D V P F T].
  constructor; [exact L|exact Tab|exact Place|now rewrite D| |exact Space|
    now rewrite P|now rewrite T|now rewrite Mask|now rewrite F|now rewrite V| |now rewrite D| |].
  - unfold FrameBounds, frameTop. rewrite P. exact B.
  - unfold Kept. rewrite D. exact Keep.
  - unfold Saved, NameSlot. rewrite D, P. exact Slots.
  - unfold NameSlot. rewrite D, P. exact Ret.
Qed.

Lemma other_spill d i j w v : (i < 27)%nat -> (j <= 27)%nat -> i <> j ->
  NameSlot d j v -> NameSlot (pinWrite d (8*i) w) j v.
Proof.
  intros I J Diff Read. unfold NameSlot in *. cbn [pinWrite setMem dmem regs].
  rewrite (@store_preserves_other_array_word (dmem d) (regs d RSP) i j w)
    by (unfold wordModulus; lia).
  exact Read.
Qed.

Lemma save b G m origin n d i v :
  Live b G m origin n d -> (i < 8)%nat -> v = savedValue i ->
  (forall j, (n <= j < i)%nat -> j = 4%nat \/ j = 6%nat) ->
  (exists old, load 8 (dmem d) (offset (regs d RSP) (8*i)) = Some old) /\
  Live b G m origin (Datatypes.S i) (pinWrite d (8*i) v).
Proof.
  intros [Layout Tab Apart Memory Bounds Space SP Table Tier Fuel Vec Keep Image Slots Ret]
    Fit Value Holes.
  assert (Region : StackAddresses G (region (offset (regs d RSP) (8*i)) 8)).
  { intros q [j [J Eq]]. subst q. rewrite offset_add.
    rewrite (@frame_offset_coordinate G d 27 (8*i+j) Layout Bounds ltac:(lia)).
    exact (@frame_byte_stack G d 27 (8*i+j) Bounds ltac:(lia)). }
  split.
  - apply load_owned. intros j J.
    rewrite <- (address_coordinate (offset (offset (regs d RSP) (8*i)) j)).
    apply (mem_stack Memory). apply Region. exists j. split; [exact J|reflexivity].
  - constructor; [exact Layout|exact Tab|exact Apart| |exact Bounds|exact Space|
      exact SP|exact Table|exact Tier|exact Fuel|exact Vec| | | |].
    + unfold pinWrite.
      eapply physical_memory_frame with (d:=d) (A:=region (offset (regs d RSP) (8*i)) 8).
      * exact Layout.
      * exact Memory.
      * exact Region.
      * apply frame_store.
      * apply store_ownership.
    + intros q Safe Arrays. rewrite pin_write_outside; [exact (Keep q Safe Arrays)|].
      intro Hit. destruct Safe as [Off|Above]; [exact (Off (Region q Hit))|].
      destruct Hit as [j [J Eq]]. subst q. rewrite SP, offset_add in Above.
      change (U (regs origin RSP) <=
        U (offset (sub (regs origin RSP) (W (8*Z.of_nat 27))) (8*i+j))) in Above.
      rewrite frame_byte_unsigned in Above by lia. lia.
    + apply (image_frame b (dmem d) _ Image). intros k Range.
      rewrite pin_write_outside; [reflexivity|].
      intro Hit. exact (proj1 (Apart k Range) (Region _ Hit)).
    + intros j J A B. destruct (Nat.eq_dec i j) as [->|Diff].
      * subst v. apply name_slot_store.
      * apply other_spill; [lia|lia|exact Diff|]. apply Slots; [|exact A|exact B].
        destruct (Nat.lt_ge_cases j n); [assumption|]. specialize (Holes j ltac:(lia)). lia.
    + apply other_spill; [lia|lia|lia|exact Ret].
Qed.

Lemma write_slot_safe G m d a i v j w :
  LayoutOk G -> MemRel G m (dmem d) -> FrameBounds G d 27 ->
  dom64 (layoutTable G) (AguaL.tier0 a) = true ->
  (i < List.length (AguaL.words m (AguaL.tier0 a)))%nat ->
  (j <= 27)%nat -> NameSlot d j w -> NameSlot (heapWrite G d a i v) j w.
Proof.
  intros Layout Memory Bounds Dom Inside J Read.
  pose proof (cell_region G m d a i Layout Memory Dom Inside) as Arr.
  pose proof (proj2 (@table_pos64_bounds _ _ Dom)) as High.
  unfold NameSlot. change (load 8 (dmem (heapWrite G d a i v))
    (offset (regs d RSP) (8*j)) = Some (U w)).
  rewrite (@frame_load _ _ _ _ 8 (cell_frame G d a i v)); [exact Read|].
  intros k K. rewrite offset_add. rewrite <- (address_coordinate (regs d RSP)), address_offset.
  eapply array_addresses_stack_safe; [exact Layout|exact High|exact Arr|].
  unfold FrameBounds, frameTop in Bounds. unfold InStack. lia.
Qed.

Lemma write b G m origin n d a i v :
  Live b G m origin n d -> (n <= 27)%nat -> Touched a ->
  (i < List.length (AguaL.words m (AguaL.tier0 a)))%nat ->
  (exists old, load 8 (dmem d) (cell G a i) = Some old) /\
  Live b G (AguaL.set64 m (AguaL.tier0 a) (address i) v) origin n (heapWrite G d a i v).
Proof.
  intros [Layout Tab Apart Memory Bounds Space SP Table Tier Fuel Vec Keep Image Slots Ret]
    Fit Target Inside.
  pose proof (touched_dom G a Tab Target) as Dom.
  pose proof (cell_region G m d a i Layout Memory Dom Inside) as Arr.
  split; [exact (cell_owned G m d a i Memory Dom Inside)|].
  constructor; [exact Layout|exact Tab|exact Apart| |exact Bounds|exact Space|
    exact SP|exact Table|exact Tier|exact Fuel|exact Vec| | | |].
  - exact (cell_memory G m d a i v Layout Memory Dom Inside).
  - intros q Safe Arrays. rewrite (frame_memory (cell_frame G d a i v)).
    + exact (Keep q Safe Arrays).
    + intro Hit. exact (Arrays a Target (Arr q Hit)).
  - apply (image_frame b (dmem d) _ Image). intros k Range.
    apply (frame_memory (cell_frame G d a i v)).
    intro Hit. exact (proj2 (Apart k Range) a Target (Arr _ Hit)).
  - intros j J A B. exact (write_slot_safe G m d a i v j _ Layout Memory Bounds
      Dom Inside ltac:(lia) (Slots j J A B)).
  - exact (write_slot_safe G m d a i v 27 _ Layout Memory Bounds Dom Inside ltac:(lia) Ret).
Qed.

End X64NanonPushFrame.
