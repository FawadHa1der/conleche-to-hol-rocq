(** Transfer the four live outer slots from reader entry to its return.
    All potential writes after the represented parent frame are accounted
    for, including the two arena words, cursor, spills and return push. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64Frames X64FullFrame
  X64CallHoare X64CheckAPinStart X64PresizeFrame X64NanonFindHead
  X64NanonPushMemory X64NanonPushFrame X64InternEntryBytes X64RomNamesHead
  X64RomParentFrame X64RomArenaReads X64RomArenaSource X64RomCopyPrepSource X64RomCopyPrepRun
  X64RomCopyReads X64RomCopyRun X64RomCommitSource X64RomCommitSteps X64RomCommitRun X64RomStringCallBytes
  X64RomStringCallRun X64RomEqOrigin X64RomEqRun
  AguaL AguaLTable AguaLTableFacts AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalSeparation AguaLPhysicalFrame AguaLPhysicalCallPush AguaLProtectedMemory
  AguaLCompilerFuel AguaLStatementPost AguaLCheckLoadedNanonPush AguaCheckerTable.
Import X64Words X64 X64Memory X64MemoryFrames X64Frames X64FullFrame
  X64CallHoare X64CheckAPinStart X64PresizeFrame X64NanonFindHead
  X64NanonPushMemory X64NanonPushFrame X64InternEntryBytes X64RomNamesHead
  X64RomParentFrame X64RomArenaReads X64RomArenaSource X64RomCopyPrepSource X64RomCopyPrepRun
  X64RomCopyReads X64RomCopyRun X64RomCommitSource X64RomCommitSteps X64RomCommitRun X64RomStringCallBytes
  X64RomStringCallRun X64RomEqOrigin X64RomEqRun
  AguaLTable AguaLTableFacts AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalSeparation AguaLPhysicalFrame AguaLPhysicalCallPush AguaLProtectedMemory
  AguaLCompilerFuel AguaLStatementPost AguaLCheckLoadedNanonPush.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64RomEqCaller.
Local Opaque load X64.store checkerTable nanonPushed copiedEq.

Lemma stack_cell G m d t a j v q :
  LayoutOk G -> MemRel G m (dmem d) ->
  dom64 (layoutTable G) (AguaL.tier0 a) = true ->
  (j < List.length (AguaL.words m (AguaL.tier0 a)))%nat ->
  InStack G (Z.to_nat (U q)) -> dmem (heapWrite G t a j v) q = dmem t q.
Proof.
  intros Layout M Dom J Stack.
  apply (frame_memory (cell_frame G t a j v) q).
  intro Touch. apply (@layout_stack_array G Layout _ Stack).
  exists (pos64 (layoutTable G) (AguaL.tier0 a)). split.
  - exact (proj2 (@table_pos64_bounds _ _ Dom)).
  - exact (cell_region G m d a j Layout M Dom J q Touch).
Qed.

Lemma stack_local G d i v q :
  LayoutOk G -> FrameBounds G d 14 -> (i + 8 <= 112)%nat ->
  U (regs d RSP) + 112 <= U q -> dmem (pinWrite d i v) q = dmem d q.
Proof.
  intros Layout Bounds I Above. apply pin_write_outside.
  intros [j [J Eq]]. subst q. rewrite offset_add in Above.
  pose proof (layout_stack_end Layout). pose proof (U_range (regs d RSP)).
  unfold FrameBounds, frameTop in Bounds.
  unfold offset in Above. rewrite U_W, Z.mod_small in Above by lia. lia.
Qed.

(** Check the two indices in Z. Rewriting the binary length from
    arena_words avoids normalizing a list with 2^32 elements. *)
Local Lemma copy_indices input pins :
  (0 < List.length (AguaL.words (nanonPushed input pins) (AguaL.tier0 0)))%nat /\
  (1 < List.length (AguaL.words (nanonPushed input pins) (AguaL.tier0 0)))%nat.
Proof.
  split; apply Nat2Z.inj_lt; rewrite arena_words; reflexivity.
Qed.

(** Match the copy loop's byte extension exactly, independently of the
    physical machine used to certify the descriptor and its array. *)
Local Lemma stack_copied G m d t j ch q :
  LayoutOk G -> MemRel G m (dmem d) ->
  dom64 (layoutTable G) (AguaL.tier0 0) = true ->
  (j < List.length (AguaL.words m (AguaL.tier0 0)))%nat ->
  InStack G (Z.to_nat (U q)) -> dmem (copied t G j ch) q = dmem t q.
Proof.
  intros Layout M Dom J Stack.
  exact (stack_cell G m d t 0 j (W (UB ch)) q Layout M Dom J Stack).
Qed.

Lemma stack_copy b G input pins origin d q :
  LayoutOk G -> layoutTable G = checkerTable -> ParentFrame b G input pins origin d ->
  InStack G (Z.to_nat (U q)) -> U (regs origin RSP) <= U q ->
  dmem (afterSecond d G) q = dmem origin q.
Proof.
  intros Layout Table Parent Stack Above.
  pose proof (pf_memory _ _ _ _ _ _ Parent) as M.
  pose proof (pf_stack _ _ _ _ _ _ Parent) as Top.
  pose proof (proj1 arena_slot) as Dom. rewrite <- Table in Dom.
  destruct (copy_indices input pins) as [First Second].
  transitivity (dmem (afterFirst d G) q).
  - exact (stack_copied G (nanonPushed input pins) d (afterFirst d G) 1 (B 113) q
      Layout M Dom Second Stack).
  - transitivity (dmem (openLoop d G) q).
    + exact (stack_copied G (nanonPushed input pins) d (openLoop d G) 0 (B 69) q
        Layout M Dom First Stack).
    + transitivity (dmem d q).
      * exact (stack_local G d 104 (copyLimit G) q Layout (pf_bounds _ _ _ _ _ _ Parent)
          ltac:(lia) ltac:(lia)).
      * apply (pf_keep _ _ _ _ _ _ Parent q (or_intror Above)).
        intros a Target Hit. apply (@layout_stack_array G Layout _ Stack).
        exists (pos64 (layoutTable G) (AguaL.tier0 a)). split; [|exact Hit].
        exact (proj2 (@table_pos64_bounds _ _ (touched_dom G a Table Target))).
Qed.

(** Keep the two commit writes symbolic. The copied machine is needed
    only when chaining this frame with the preceding copy frame. *)
Local Lemma args_mem d : dmem (argsReady d) = dmem d.
Proof. reflexivity. Qed.

Local Lemma spill_mem d :
  dmem (pinWrite (setReg d RAX (W 0)) 40 (W 0)) = dmem (pinWrite d 40 (W 0)).
Proof. reflexivity. Qed.

Local Lemma commit_mem G d :
  dmem (postCommit G d) = dmem (pinWrite (committed G d) 40 (W 0)).
Proof.
  unfold postCommit. rewrite args_mem. exact (spill_mem (committed G d)).
Qed.

Local Lemma commit_stack G input pins d q :
  LayoutOk G -> layoutTable G = checkerTable ->
  FrameBounds G d 14 -> MemRel G (copiedEq input pins) (dmem d) ->
  InStack G (Z.to_nat (U q)) -> U (regs d RSP) + 112 <= U q ->
  dmem (postCommit G d) q = dmem d q.
Proof.
  intros Layout Table Bounds M Stack Above. rewrite commit_mem.
  transitivity (dmem (committed G d) q).
  - assert (Fits : (40 + 8 <= 112)%nat) by lia.
    exact (stack_local G (committed G d) 40 (W 0) q Layout Bounds Fits Above).
  - pose proof (proj1 control_slot) as Dom. rewrite <- Table in Dom.
    assert (Fit : (0 < List.length (AguaL.words (copiedEq input pins) (AguaL.tier0 1)))%nat).
    { apply Nat2Z.inj_lt. rewrite control_room. reflexivity. }
    exact (stack_cell G (copiedEq input pins) d (summed d) 1 0 (W 2) q
      Layout M Dom Fit Stack).
Qed.

Lemma entry_keeps b G input pins origin v q :
  LayoutOk G -> layoutTable G = checkerTable ->
  OuterSlots b G origin -> StringEntryResult b G input pins origin v ->
  InStack G (Z.to_nat (U q)) -> U (regs origin RSP) <= U q ->
  dmem (machine v) q = dmem origin q.
Proof.
  intros Layout Table Outer Entry Stack Above.
  destruct (se_prior _ _ _ _ _ _ Entry) as [u [Commit [Call _]]].
  destruct (cm_prior _ _ _ _ _ _ Commit) as [c [Copy [Post _]]].
  destruct (copy_prior _ _ _ _ _ _ Copy) as [p [Prep [After _]]].
  pose proof (cp_frame _ _ _ _ _ _ Prep) as Parent.
  pose proof (pf_stack _ _ _ _ _ _ Parent) as Top.
  pose proof (outer_space _ _ _ Outer) as Space.
  assert (CopySP : regs (machine c) RSP = regs (machine p) RSP).
  { rewrite After. reflexivity. }
  assert (SP : regs (machine u) RSP = regs (machine p) RSP).
  { rewrite Post. exact CopySP. }
  assert (Room : CallRoom G (burned (machine u))).
  { unfold CallRoom. rewrite burned_frame by discriminate. rewrite SP. lia. }
  transitivity (dmem (machine u) q).
  - rewrite Call. apply (full_memory (call_effects (burned (machine u)) (returnPC b)) q).
    intros [j [J Eq]]. subst q.
    rewrite (@call_byte_unsigned G (burned (machine u)) j Room J) in Above.
    rewrite burned_frame in Above by discriminate. rewrite SP in Above. lia.
  - rewrite Post. transitivity (dmem (machine c) q).
    + pose proof (copy_final _ _ _ _ _ _ Copy) as LoopEnd.
      apply (commit_stack G input pins (machine c) q Layout Table
        (loop_bounds _ _ _ _ _ _ LoopEnd) (loop_mem _ _ _ _ _ _ LoopEnd) Stack).
      rewrite CopySP, Top. exact Above.
    + rewrite After.
      exact (stack_copy b G input pins origin (machine p) q Layout Table Parent Stack Above).
Qed.

Lemma outer_slot b G input pins origin v m u i value :
  LayoutOk G -> layoutTable G = checkerTable ->
  OuterSlots b G origin -> StringEntryResult b G input pins origin v ->
  RomEqResult b G m v u -> (i <= 5)%nat ->
  NameSlot origin (Datatypes.S i) value -> NameSlot (machine u) i value.
Proof.
  intros Layout Table Outer Entry Result I Read.
  pose proof (outer_space _ _ _ Outer) as Initial.
  pose proof (eq_space _ _ _ _ _ Result) as Final.
  pose proof (outer_bounds _ _ _ Outer) as Bounds.
  pose proof (eq_post _ _ _ _ _ Result) as Post.
  assert (At : offset (regs (machine u) RSP) (8*i) =
      offset (regs origin RSP) (8*Datatypes.S i)).
  { unfold offset. f_equal. lia. }
  unfold NameSlot in Read |- *. rewrite At, <- Read.
  apply load_ext. intros j J. rewrite offset_add.
  pose (q := offset (regs origin RSP) (8*Datatypes.S i+j)).
  assert (Location : U q = U (regs origin RSP) + Z.of_nat (8*Datatypes.S i+j)).
  { unfold q, offset. rewrite U_W. apply Z.mod_small.
    pose proof (layout_stack_end Layout). pose proof (U_range (regs origin RSP)).
    unfold FrameBounds, frameTop in Bounds. lia. }
  assert (Stack : InStack G (Z.to_nat (U q))).
  { unfold FrameBounds, frameTop in Bounds. unfold InStack. lia. }
  change (dmem (machine u) q = dmem origin q).
  transitivity (dmem (machine v) q).
  - apply (pres_outside (tp_memory Post)).
    unfold WritableAddress, Writable. intros [[Low High]|[Array|[Res|Global]]].
    + pose proof (tp_stack Post) as Top. lia.
    + exact (@layout_stack_array G Layout _ Stack Array).
    + exact (@layout_table_stack G Layout _ (result_in_table Res) Stack).
    + exact (@layout_table_stack G Layout _ (global_in_table Global) Stack).
  - exact (entry_keeps b G input pins origin v q Layout Table Outer Entry Stack ltac:(lia)).
Qed.

Record ReturnedSlots b G d : Prop := {
  rs_bounds : FrameBounds G d 5;
  rs_cursor : NameSlot d 0 (W 0);
  rs_count : NameSlot d 1 (W 51);
  rs_index : NameSlot d 2 (W 1);
  rs_return : NameSlot d 5 (afterRomNamesCall b)
}.

Theorem return_slots b G input pins origin v m u :
  LayoutOk G -> layoutTable G = checkerTable ->
  OuterSlots b G origin -> StringEntryResult b G input pins origin v ->
  RomEqResult b G m v u -> ReturnedSlots b G (machine u).
Proof.
  intros Layout Table Outer Entry Result.
  constructor.
  - pose proof (outer_space _ _ _ Outer).
    pose proof (eq_space _ _ _ _ _ Result).
    pose proof (outer_bounds _ _ _ Outer).
    unfold FrameBounds, frameTop in *. lia.
  - exact (outer_slot b G input pins origin v m u 0 _ Layout Table Outer Entry Result
      ltac:(lia) (outer_start _ _ _ Outer)).
  - exact (outer_slot b G input pins origin v m u 1 _ Layout Table Outer Entry Result
      ltac:(lia) (outer_count _ _ _ Outer)).
  - exact (outer_slot b G input pins origin v m u 2 _ Layout Table Outer Entry Result
      ltac:(lia) (outer_index _ _ _ Outer)).
  - exact (outer_slot b G input pins origin v m u 5 _ Layout Table Outer Entry Result
      ltac:(lia) (outer_return _ _ _ Outer)).
Qed.

End X64RomEqCaller.
Print Assumptions X64RomEqCaller.entry_keeps X64RomEqCaller.return_slots.
