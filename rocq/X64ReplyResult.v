(** The ca_ok epilogue writes the three upper result cells. Their
    ownership follows from MemRel. The loader and source memory facts
    are preserved after each write, before the next numeric fetch. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64MemoryOwnership
  X64Frames X64Ownership X64CodeOverlay X64AbiMemRelHidden X64CheckerTrampoline
  AguaLTable AguaLTableFacts AguaLHeapView AguaLCompilerLeaf AguaLCompileContext
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalRegions AguaLProtectedMemory
  AguaLPhysicalResultRegions AguaLPhysicalResultSafety AguaLCompilerOutcome
  AguaL AguaCheckerTable.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64MemoryOwnership
  X64Frames X64Ownership X64CodeOverlay X64AbiMemRelHidden X64CheckerTrampoline
  AguaLTable AguaLTableFacts AguaLHeapView AguaLCompilerLeaf AguaLCompileContext
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalRegions AguaLProtectedMemory
  AguaLPhysicalResultRegions AguaLPhysicalResultSafety AguaLCompilerOutcome.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64ReplyResult.

(** Like physical_memory_frame, but the allowed footprint consists of
    result cells. The source sees no changes in any of the arrays,
    globals, descriptors, or ROM. *)
Theorem result_memory_frame G m d u A : LayoutOk G -> MemRel G m (dmem d) -> ResultAddresses G A ->
  Frame A d u -> Keeps d u -> MemRel G m (dmem u).
Proof.
  intros L M St F K; constructor.
  - exact (mem_size8 M).
  - exact (mem_size64 M).
  - intros a Dom i value At; rewrite (frame_memory F); [exact (mem_get8 M a Dom i At)|].
    assert (I : (i<arraySize G (pos8 (layoutTable G) a))%nat).
    { rewrite <-(mem_size8 M a Dom); apply nth_error_Some; rewrite At; discriminate. }
    pose proof (@table_pos8_bounds (layoutTable G) a Dom) as P.
    apply result_safe_array with (G:=G); [exact L|exact St|apply byte_cell_array; assumption|apply byte_cell_bound; assumption].
  - intros a Dom i value At; rewrite (@frame_load A d u _ 8 F); [exact (mem_get64 M a Dom i At)|].
    assert (I : (i<arraySize G (pos64 (layoutTable G) a))%nat).
    { rewrite <-(mem_size64 M a Dom); apply nth_error_Some; rewrite At; discriminate. }
    pose proof (@table_pos64_bounds (layoutTable G) a Dom) as [P B].
    intros j J; rewrite address_offset; apply result_safe_array with (G:=G);
      [exact L|exact St|apply word_cell_array; assumption|apply word_cell_bound; assumption].
  - rewrite (@frame_load A d u _ 8 F); [exact (mem_limit M)|].
    replace (tableCell G 8) with (address (tableAddress G+8)) by (unfold tableCell,address; rewrite Nat2Z.inj_add; reflexivity).
    apply result_safe_descriptor_word with (G:=G); [exact L|exact St|].
    intros i I; unfold InDescriptor,descriptorEnd; lia.
  - intros p P; rewrite (@frame_load A d u _ 8 F); [exact (mem_base M P)|].
    rewrite base_cell; apply result_safe_descriptor_word with (G:=G); [exact L|exact St|intros; unfold InDescriptor,baseAddress,descriptorEnd; lia].
  - intros p P; rewrite (@frame_load A d u _ 8 F); [exact (mem_length M P)|].
    rewrite length_cell; apply result_safe_descriptor_word with (G:=G); [exact L|exact St|intros; unfold InDescriptor,lengthAddress,descriptorEnd; lia].
  - intros p P B; rewrite (@frame_load A d u _ 8 F); [exact (mem_halves M P B)|].
    rewrite halves_cell; apply result_safe_descriptor_word with (G:=G); [exact L|exact St|intros; unfold InDescriptor,halvesAddress,descriptorEnd; lia].
  - intros i value At; rewrite (frame_memory F); [exact (mem_rom M i At)|].
    assert (I : (i < List.length (rom (layoutTable G)))%nat).
    { apply nth_error_Some. rewrite At. discriminate. }
    eapply result_safe_table; [exact L|exact St|apply rom_byte_table; exact I|].
    apply result_not_descriptor. pose proof (rom_padded (layoutTable G)).
    unfold romStart,descriptorEnd. lia.
  - intros x S; apply K,(mem_stack M),S.
  - intros x S; apply K,(mem_result M),S.
  - intros g B; rewrite (@frame_load A d u _ 8 F); [exact (mem_global M B)|].
    intros i I. rewrite address_offset. eapply result_safe_table; [exact L|exact St| |].
    + apply global_in_table,global_cell; assumption.
    + apply global_not_result,global_cell; assumption.
Qed.

Lemma checker_return_info :
  nres checkerTable = 9%nat /\ resBase checkerTable = 42888 /\ args checkerTable = 43008.
Proof.
  pose proof (checker_trampoline_args 0 0 0 0 0) as Args.
  change (args checkerTable = 43008) in Args.
  split; [reflexivity | split; [|exact Args]].
  change (resBase checkerTable + 8*3 + 8*12 = 43008) in Args.
  lia.
Qed.

Local Opaque checkerTable.
Definition resultCell G j := address (resultAddress G j).
Definition clearCell G j d :=
  setMem d (store 8 (dmem d) (resultCell G j) (U (W 0))).

Lemma checker_result_address G d i :
  layoutTable G = checkerTable ->
  U (regs d R15) = Z.of_nat (tableAddress G) ->
  addr d (slot R15 (42888+8*Z.of_nat (i-6)%nat)) = resultCell G i.
Proof.
  intros Table Base.
  change (W (U (regs d R15) + (42888+8*Z.of_nat (i-6)%nat) + 0) =
    W (Z.of_nat (resultAddress G i))).
  rewrite Base, Z.add_0_r, result_offset.
  unfold resOff. rewrite Table, (proj1 (proj2 checker_return_info)). reflexivity.
Qed.

Lemma checker_result_range G i :
  layoutTable G = checkerTable -> (6 <= i < 9)%nat ->
  (maxRes <= i < nres (layoutTable G))%nat.
Proof.
  intros Table I. rewrite Table, (proj1 checker_return_info). exact I.
Qed.

Record InPlace image G m d : Prop := {
  ip_heap : MemRel G m (dmem d);
  ip_base : U (regs d R15) = Z.of_nat (tableAddress G);
  ip_code : LoadedImage image (dmem d)
}.

Theorem cleared_cell image G m j d :
  LayoutOk G -> layoutTable G = checkerTable ->
  LayoutApart image G -> (6 <= j < 9)%nat -> InPlace image G m d ->
  (exists z, load 8 (dmem d) (resultCell G j) = Some z) /\
  InPlace image G m (clearCell G j d) /\
  Pres G (stackHigh G) (dmem d) (dmem (clearCell G j d)).
Proof.
  intros Layout Table Apart J [Heap Base Image].
  pose proof (checker_result_range G j Table J) as Range.
  pose proof (@result_region_addresses G j Layout Range) as Cells.
  assert (F : Frame (region (resultCell G j) 8) d (clearCell G j d)).
  { exact (@frame_store 8 d (resultCell G j) (U (W 0))). }
  assert (Keep : Keeps d (clearCell G j d)).
  { exact (@store_ownership 8 (dmem d) (resultCell G j) (U (W 0))). }
  split.
  - apply (proj2 (@load_owned 8 (dmem d) (resultCell G j))).
    intros i I. unfold resultCell. rewrite address_offset.
    apply (mem_result Heap). exact (@result_cell G j i Range I).
  - split.
    + constructor.
      * exact (result_memory_frame G m d (clearCell G j d) _ Layout Heap Cells F Keep).
      * exact Base.
      * intros q v H. rewrite (frame_memory F); [exact (Image q v H)|].
        intro Hit. pose proof (Cells q Hit) as Result.
        pose proof (Apart _ (or_introl (result_in_table Result))) as NoneHere.
        rewrite address_coordinate, H in NoneHere. discriminate.
    + refine (@pres_of_memory_frame G (stackHigh G) _ d (clearCell G j d) Keep F _).
      intros q Hit. exact (@result_addresses_writable G _ (stackHigh G) q Cells Hit).
Qed.

Lemma previous_result G d j i :
  LayoutOk G -> layoutTable G = checkerTable ->
  (6 <= j < 9)%nat -> (6 <= i < 9)%nat -> j <> i ->
  load 8 (dmem (clearCell G j d)) (resultCell G i) =
  load 8 (dmem d) (resultCell G i).
Proof.
  intros Layout Table J I Diff.
  refine (@frame_load _ d (clearCell G j d) _ 8
    (@frame_store 8 d (resultCell G j) (U (W 0))) _).
  intros k K. exact (@result_region_disjoint G j i k Layout
    (checker_result_range G j Table J) (checker_result_range G i Table I) Diff K).
Qed.

Lemma current_result G d j :
  load 8 (dmem (clearCell G j d)) (resultCell G j) = Some (U (W 0)).
Proof. exact (load_store_word (dmem d) (resultCell G j) (W 0)). Qed.

Definition clearRegs d :=
  setReg (setReg (setReg (setReg (setReg d RDI (W 0))
    R8 (W 0)) R9 (W 0)) R10 (W 0)) R11 (W 0).
Definition cleared G d := clearCell G 8 (clearCell G 7 (clearCell G 6 (clearRegs d))).
Definition successful G d := setReg (cleared G d) RDX (W 0).

Theorem upper_zeros G d :
  LayoutOk G -> layoutTable G = checkerTable ->
  ProgramResults G [regs d RAX] (successful G d).
Proof.
  intros Layout Table. unfold ProgramResults.
  rewrite Table, (proj1 checker_return_info). split; [cbn; lia |].
  assert (Upper : forall (u:data) i, (6 <= i)%nat ->
      load 8 (dmem u) (resultCell G i) = Some (U (W 0)) ->
      ProgramResultAt G (setReg u RDX (W 0)) i (W 0)).
  { intros u j J Read; unfold ProgramResultAt;
    rewrite (proj2 (Nat.ltb_ge j maxRes) J); exact Read. }
  intros [|[|[|[|[|[|[|[|[|i]]]]]]]]] I.
  10: lia.
  1-6: reflexivity.
  - refine (Upper (cleared G d) 6%nat ltac:(lia) _).
    pose (a := clearCell G 6 (clearRegs d)).
    pose (b := clearCell G 7 a).
    exact (eq_trans (previous_result G b 8 6 Layout Table ltac:(lia) ltac:(lia) ltac:(lia))
      (eq_trans (previous_result G a 7 6 Layout Table ltac:(lia) ltac:(lia) ltac:(lia))
        (current_result G (clearRegs d) 6))).
  - refine (Upper (cleared G d) 7%nat ltac:(lia) _).
    pose (a := clearCell G 6 (clearRegs d)).
    exact (eq_trans (previous_result G (clearCell G 7 a) 8 7 Layout Table
      ltac:(lia) ltac:(lia) ltac:(lia)) (current_result G a 7)).
  - exact (Upper (cleared G d) 8%nat ltac:(lia)
      (current_result G (clearCell G 7 (clearCell G 6 (clearRegs d))) 8)).
Qed.
End X64ReplyResult.
