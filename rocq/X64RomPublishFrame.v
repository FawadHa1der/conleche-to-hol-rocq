(** The four stores use the current frame and represented heap. In
    particular the descriptor read and instruction image are available
    again after each write, without assuming a persistent vector pointer. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64PresizeReads X64NanonPushMemory
  X64RomNamesHead X64RomVectorMemory X64RomPairFrame X64CodeOverlay X64InternalImage
  X64AbiMemRelHidden X64RomPublishBytes X64RomPublishGuard X64RomPublishSteps
  AguaLCompilerLeaf AguaLPhysicalLayout AguaLPhysicalMemory AguaLStatementPost
  AguaLPhysicalFrame AguaLReservedTail AguaCheckerTable X64RomPublishCell.
Import X64Words X64 X64Memory X64PresizeReads X64NanonPushMemory
  X64RomNamesHead X64RomVectorMemory X64RomPairFrame X64CodeOverlay X64InternalImage
  X64AbiMemRelHidden X64RomPublishBytes X64RomPublishGuard X64RomPublishSteps
  AguaLCompilerLeaf AguaLPhysicalLayout AguaLPhysicalMemory AguaLStatementPost
  AguaLPhysicalFrame AguaLReservedTail X64RomPublishCell.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64RomPublishFrame.
Local Opaque load X64.store checkerTable.

Record WriteFrame b G m d ls zero ret t : Prop := {
  wf_memory : MemRel G m (dmem t);
  wf_image : LoadedImage (checkerImage b) (dmem t);
  wf_room : room m;
  wf_bounds : FrameBounds G t 5;
  wf_space : Distance G t = 1073741712;
  wf_table : U (regs t R15) = Z.of_nat (tableAddress G);
  wf_fuel : regs t R14 = regs d R14;
  wf_list : NameSlot t 1 ls;
  wf_zero : NameSlot t 2 zero;
  wf_sort : NameSlot t 4 (regs d RAX);
  wf_ret : NameSlot t 5 ret;
  wf_post : SPost G 5 d t
}.

Lemma write_start b G m d s ls zero ret :
  room m -> PublishReady b G m d s ->
  NameSlot d 1 ls -> NameSlot d 2 zero -> NameSlot d 5 ret ->
  WriteFrame b G m d ls zero ret (machine s).
Proof.
  intros Room [_ _ Memory Image Bounds Space Table Fuel _ _ _ Sort Other Post] L Zero Ret.
  constructor.
  - exact Memory.
  - exact Image.
  - exact Room.
  - exact Bounds.
  - exact Space.
  - exact Table.
  - exact Fuel.
  - exact (Other 1%nat ls ltac:(lia) ltac:(lia) L).
  - exact (Other 2%nat zero ltac:(lia) ltac:(lia) Zero).
  - exact Sort.
  - exact (Other 5%nat ret ltac:(lia) ltac:(lia) Ret).
  - exact Post.
Qed.

Record WriteStage b G m d ls zero ret t k v u : Prop := {
  ws_base : load 8 (dmem t) (addr t (slot R15 1120)) = Some (U (headerBase G 128));
  ws_owned : CellOwned G t k;
  ws_change : CellChange G t k v u;
  ws_frame : WriteFrame b G (update m k v) d ls zero ret u
}.

Lemma write_advance b G m d ls zero ret t k v u :
  LayoutOk G -> layoutTable G = checkerTable -> LayoutApart (checkerImage b) G ->
  WriteFrame b G m d ls zero ret t -> (k <= 54)%nat ->
  dmem u = dmem (heapWrite G t 128 k v) ->
  (forall r, r <> RAX -> r <> RCX -> regs u r = regs t r) ->
  WriteStage b G m d ls zero ret t k v u.
Proof.
  intros Layout Table Apart [M Loaded Room Bounds Dist Base Fuel L Zero Sort Ret Post]
    K Memory Kept.
  pose proof (Kept RSP ltac:(discriminate) ltac:(discriminate)) as SP.
  pose proof (Kept R14 ltac:(discriminate) ltac:(discriminate)) as Counter.
  pose proof (Kept R15 ltac:(discriminate) ltac:(discriminate)) as Header.
  destruct (write_cell b G m t k v u Layout Table Apart Bounds M Loaded Room K Memory SP)
    as [Own New Image Preserved Slots Read].
  assert (Step : SPost G 5 t u).
  { constructor.
    - exact SP.
    - apply Kept; discriminate.
    - exact Header.
    - rewrite Counter. apply Z.le_refl.
    - exact Preserved. }
  constructor.
  - exact (vector_base G m t Table M Base).
  - exact Own.
  - exact Read.
  - constructor.
    + exact New.
    + exact Image.
    + exact (update_room m k v Room).
    + unfold FrameBounds, frameTop. rewrite SP. exact Bounds.
    + unfold Distance. rewrite SP. exact Dist.
    + rewrite Header. exact Base.
    + exact (eq_trans Counter Fuel).
    + exact (Slots 1%nat ls ltac:(lia) L).
    + exact (Slots 2%nat zero ltac:(lia) Zero).
    + exact (Slots 4%nat (regs d RAX) ltac:(lia) Sort).
    + exact (Slots 5%nat ret ltac:(lia) Ret).
    + exact (@spost_trans G 5 d t u Post Step).
Qed.

Theorem write_handle b G m d ls zero ret t k v :
  LayoutOk G -> layoutTable G = checkerTable -> LayoutApart (checkerImage b) G ->
  WriteFrame b G m d ls zero ret t -> (k <= 54)%nat ->
  WriteStage b G m d ls zero ret t k v (handleWrite G t k v).
Proof.
  intros Layout Table Apart Frame K.
  exact (write_advance b G m d ls zero ret t k v (handleWrite G t k v)
    Layout Table Apart Frame K (handle_memory G t k v) (handle_register G t k v)).
Qed.

Theorem write_count b G m d ls zero ret t :
  LayoutOk G -> layoutTable G = checkerTable -> LayoutApart (checkerImage b) G ->
  WriteFrame b G m d ls zero ret t ->
  WriteStage b G m d ls zero ret t 0 (W 1) (countWrite G t).
Proof.
  intros Layout Table Apart Frame.
  refine (write_advance b G m d ls zero ret t 0 (W 1) (countWrite G t)
    Layout Table Apart Frame ltac:(lia) (count_memory G t) _).
  intros r A _. exact (count_register G t r A).
Qed.

End X64RomPublishFrame.
