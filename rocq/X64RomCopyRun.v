(** Run the copy on the current machine. The second MOVZX and all
    later instructions use the physical heap after the first write. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64CompilerBin
  X64PinReads X64PresizeReads X64PresizeGroups X64RomNamesHead
  X64RomNameBytes X64RomNameHead X64RomParentFrame X64RomParentSteps
  X64RomBlock X64RomBlockFrame X64RomCopyPrepSource X64RomCopyPrepRun
  X64RomCopyBytes X64RomCopyStore X64RomCopySteps X64RomCopyReads
  X64NanonResumeNumeric X64ExecutionBound X64NumericExecution
  AguaL AguaLAbiInitialHeap AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalFrame AguaLCheckLoadedNanonPush AguaCheckerTable AguaCheckerInlinedData.
Import X64Words X64 X64Memory X64MemoryFrames X64CompilerBin
  X64PinReads X64PresizeReads X64PresizeGroups X64RomNamesHead
  X64RomNameBytes X64RomNameHead X64RomParentFrame X64RomParentSteps
  X64RomBlock X64RomBlockFrame X64RomCopyPrepSource X64RomCopyPrepRun
  X64RomCopyBytes X64RomCopyStore X64RomCopySteps X64RomCopyReads
  X64NanonResumeNumeric X64ExecutionBound X64NumericExecution
  AguaLAbiInitialHeap AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalFrame AguaLCheckLoadedNanonPush.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64RomCopyRun.
Local Lemma complete (Q : state -> Prop) s : Q s -> resume 0 Q s.
Proof. exact (fun H => H). Qed.
Local Opaque resume load X64.store nanonPushed checkerTable AguaCheckerInlinedData0001.

Definition Protected b G := forall i, inside copyBlock i -> OffArena G (romNameOffset b i).
Definition copied d G j ch := finish d ch (StoreAddress G j) (copyLimit G).
Definition PreservedArena G d t := forall q, OffArena G q -> dmem t q = dmem d q.
Record Loop b G m d i j : Prop := {
  loop_mem : MemRel G m (dmem d);
  loop_image : BlockImage copyBlock b (dmem d);
  loop_bounds : FrameBounds G d 14;
  loop_slot : NameSlot d 13 (copyLimit G);
  loop_src : regs d RCX = srcAt G i;
  loop_dst : regs d RDX = StoreAddress G j
}.

Lemma iteration b G m d i j ch more :
  layoutTable G = checkerTable -> LayoutOk G -> Protected b G ->
  Loop b G m d i j ->
  nth_error (AguaL.bytes m pinsArray) i = Some ch ->
  Z.of_nat j < Z.of_nat (List.length (AguaL.words m (AguaL.tier0 0))) ->
  (U (srcAt G (i+1)) <? U (copyLimit G)) = more ->
  let t := copied d G j ch in
  Loop b G (AguaL.set64 m (AguaL.tier0 0) (W (Z.of_nat j)) (W (UB ch))) t (i+1) (j+1) /\
  PreservedArena G d t /\
  forall n Q, resume n Q (State t (destination b more)) ->
    resume (6+n) Q (State d (romNameOffset b 727)).
Proof.
  intros Table Layout Off [M Code Bounds Slot Src Dst] Read Room Test t.
  destruct (write G m (dmem d) j (W (UB ch)) Table Layout M Room) as [Own [After Safe]].
  assert (Kept : PreservedArena G d t) by exact Safe.
  assert (Saved : BlockImage copyBlock b (dmem t)).
  { apply (block_frame Code). intros k H. exact (Kept _ (Off k H)). }
  pose proof (save_slot G d t 13 (copyLimit G) Table Layout Bounds eq_refl Kept
    ltac:(lia) Slot) as Limit.
  split.
  - constructor.
    + exact After.
    + exact Saved.
    + exact Bounds.
    + exact Limit.
    + unfold t, copied. now rewrite inc_src, Src, plus_one.
    + unfold t, copied. now rewrite inc_dst, Dst, plus_word.
  - split; [exact Kept|]. intros n Q Next.
    refine (one_copy b d ch (StoreAddress G j) (copyLimit G) more n Q Code
      _ Dst Own Saved Limit _ Next).
    + rewrite Src. exact (pin_cell G m (dmem d) i ch Table M Read).
    + rewrite add_comm, Src, plus_one. exact Test.
Qed.

Definition openLoop d G := enter d (copyLimit G).

Lemma open_copy b G input pins origin u :
  FrameAccess copyBlock b G -> layoutTable G = checkerTable ->
  PrepResult b G input pins origin u -> BlockImage copyBlock b (dmem (machine u)) ->
  U (srcAt G 10) < U (copyLimit G) ->
  let d := machine u in let a := openLoop d G in
  Loop b G (nanonPushed input pins) a 10 0 /\ Preserves G d a /\
  (forall j v, (j <= 14)%nat -> j <> 13%nat -> NameSlot d j v -> NameSlot a j v) /\
  forall n Q, resume n Q (State a (romNameOffset b 727)) -> resume (5+n) Q u.
Proof.
  intros Access Table Prior Image Less d a.
  pose proof (live_start (cp_frame _ _ _ _ _ _ Prior) Image) as F.
  destruct (live_store 13 (copyLimit G) Access F ltac:(lia)) as [Own [Saved Slot]].
  pose proof (live_parent Saved) as Parent.
  assert (Src : regs d RCX = srcAt G 10) by exact (cp_src _ _ _ _ _ _ Prior).
  assert (Dst : regs d RDX = StoreAddress G 0).
  { unfold StoreAddress. rewrite offset_zero. exact (cp_dst _ _ _ _ _ _ Prior). }
  split.
  - constructor.
    + exact (pf_memory _ _ _ _ _ _ Parent).
    + exact (live_image Saved).
    + exact (pf_bounds _ _ _ _ _ _ Parent).
    + exact Slot.
    + exact Src.
    + exact Dst.
  - split; [exact (live_keep Saved)|]. split.
    + intros j v J Diff Before.
      exact (reader_slot_other d 13 j (copyLimit G) v ltac:(lia) J ltac:(lia) Before).
    + intros n Q Next. refine (resume_at_pc (5+n) Q u _ (cp_pc _ _ _ _ _ _ Prior) _).
      exact (begin_copy b d (copyLimit G) n Q Image (cp_size _ _ _ _ _ _ Prior)
        ltac:(rewrite Src; exact (plus_two G)) ltac:(rewrite Src; exact Less)
        Own (live_image Saved) Slot Next).
Qed.

Definition afterFirst d G := copied (openLoop d G) G 0 (B 69).
Definition afterSecond d G := copied (afterFirst d G) G 1 (B 113).
Definition KeepsCode G d t := forall q,
  ~ InStack G (Z.to_nat (U q)) -> OffArena G q -> dmem t q = dmem d q.

Record CopyResult b G input pins origin v : Prop := {
  copy_pc : pc v = romNameOffset b 749;
  copy_prior : exists u, PrepResult b G input pins origin u /\
    machine v = afterSecond (machine u) G /\
    (forall j value, (j <= 14)%nat -> j <> 13%nat ->
      NameSlot (machine u) j value -> NameSlot (machine v) j value);
  copy_final : Loop b G (copiedEq input pins) (machine v) 12 2;
  copy_first : load 8 (dmem (machine v)) (StoreAddress G 0) = Some (U (W 69));
  copy_second : load 8 (dmem (machine v)) (StoreAddress G 1) = Some (U (W 113));
  copy_source : CopySource input pins
}.

Local Lemma room_from_cell (xs ys : list byte) :
  xs = ys -> nth_error xs 11 = Some (B 113) -> (12 <= List.length ys)%nat.
Proof.
  intros Eq Read. subst ys. change (11 < List.length xs)%nat.
  apply nth_error_Some. rewrite Read. discriminate.
Qed.

Theorem read_copy b G input pins extra origin u :
  FrameAccess copyBlock b G -> Protected b G -> layoutTable G = checkerTable ->
  pins = AguaCheckerInlinedData0001 ++ extra ->
  PrepResult b G input pins origin u -> BlockImage copyBlock b (dmem (machine u)) ->
  forall bits, exists v rest, drive numericExecute 17 u bits = Some (v,rest) /\
    CopyResult b G input pins origin v /\ regs (machine v) RSP = regs (machine u) RSP /\
    KeepsCode G (machine u) (machine v).
Proof.
  intros Access Off Table Prefix Prior Image bits.
  pose (d := machine u). pose (a := openLoop d G).
  pose (e := afterFirst d G). pose (t := afterSecond d G).
  pose proof (wb_layout _ _ _ Access) as Layout.
  pose proof (pf_memory _ _ _ _ _ _ (cp_frame _ _ _ _ _ _ Prior)) as M.
  destruct (pin_cells input pins extra Prefix) as [E q].
  assert (Room : (12 <= List.length (AguaL.bytes (nanonPushed input pins) pinsArray))%nat).
  { exact (room_from_cell _ _ (copied_pins input pins) q). }
  destruct (source_window G _ _ Table Layout M Room) as [Start More].
  destruct (open_copy b G input pins origin u Access Table Prior Image Start)
    as [First [Keep [Locals Open]]].
  destruct (copy_room input pins) as [Cell0 Cell1].
  destruct (iteration b G (nanonPushed input pins) a 10 0 (B 69) true Table Layout Off
    First E Cell0 (proj2 (Z.ltb_lt _ _) More)) as [Middle [SafeE WriteE]].
  assert (Second : Loop b G (copiedE input pins) e 11 1) by exact Middle.
  destruct (iteration b G (copiedE input pins) e 11 1 (B 113) false Table Layout Off
    Second q Cell1 (Z.ltb_irrefl (U (copyLimit G)))) as [Last [SafeQ WriteQ]].
  pose (out := State t (romNameOffset b 749)).
  pose (Q := fun z => z = out).
  assert (Run : resume 17 Q u).
  { exact (Open 12%nat Q (WriteE 6%nat Q (WriteQ 0%nat Q (complete Q out eq_refl)))). }
  destruct (runs _ _ _ Run bits) as [v [rest [Exec Eq]]].
  change (v = out) in Eq. subst v.
  assert (Save : PreservedArena G a t).
  { intros x H. exact (eq_trans (SafeQ x H) (SafeE x H)). }
  exists out,rest. split; [exact Exec|]. split.
  - destruct (copy_values (dmem a) G) as [ReadE ReadQ].
    constructor.
    + reflexivity.
    + exists u. split; [exact Prior|]. split; [reflexivity|].
      intros j value J Diff Before.
      exact (save_slot G a t j value Table Layout (loop_bounds _ _ _ _ _ _ First)
        eq_refl Save J (Locals j value J Diff Before)).
    + exact Last.
    + exact ReadE.
    + exact ReadQ.
    + exact (cp_source _ _ _ _ _ _ Prior).
  - split; [reflexivity|]. intros x Stack Away.
    exact (eq_trans (Save x Away) (Keep x Stack)).
Qed.

End X64RomCopyRun.
