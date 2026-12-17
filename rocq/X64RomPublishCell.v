(** Single physical word write in reserved vector 128. The same length
    invariant gives both source bounds and physical ownership at each
    successive store. All other vector words through index 54, all six
    caller words and the full linked text are retained. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64Frames
  X64MemoryOwnership X64Ownership X64PresizeReads X64NanonPushMemory X64InternEntrySteps
  X64RomNamesHead X64CodeOverlay X64InternalImage X64AbiMemRelHidden
  AguaL AguaLTable AguaLTableFacts AguaLBceState AguaLReservedTail AguaLPhysicalLayout
  AguaLPhysicalMemory AguaLPhysicalArrayRegions AguaLProtectedMemory AguaLStatementPost
  AguaLPhysicalFrame AguaCheckerTable.
Import X64Words X64 X64Memory X64MemoryFrames X64Frames
  X64MemoryOwnership X64Ownership X64PresizeReads X64NanonPushMemory X64InternEntrySteps
  X64RomNamesHead X64CodeOverlay X64InternalImage X64AbiMemRelHidden
  AguaLTable AguaLTableFacts AguaLBceState AguaLReservedTail AguaLPhysicalLayout
  AguaLPhysicalMemory AguaLPhysicalArrayRegions AguaLProtectedMemory AguaLStatementPost
  AguaLPhysicalFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64RomPublishCell.
Local Opaque load X64.store checkerTable.

Definition update m k v := AguaL.set64 m (AguaL.tier0 128) (address k) v.
Definition CellOwned G d k := exists old, load 8 (dmem d) (cell G 128 k) = Some old.
Definition AtCell G d k v := load 8 (dmem d) (cell G 128 k) = Some (U v).

Lemma update_room m k v : room m -> room (update m k v).
Proof. unfold room, update. rewrite size_set64. exact (fun M => M). Qed.

Lemma update_written m ls zero sort :
  update (update (update (update m 52 ls) 53 zero) 54 sort) 0 (W 1) =
  written m ls zero sort.
Proof. reflexivity. Qed.

Record CellChange G d k v t : Prop := {
  cc_read : AtCell G t k v;
  cc_keep : forall i w, (i <= 54)%nat -> k <> i -> AtCell G d i w -> AtCell G t i w
}.

Lemma cell_change G d k v t :
  (k <= 54)%nat -> dmem t = dmem (heapWrite G d 128 k v) ->
  CellChange G d k v t.
Proof.
  intros K Same. constructor.
  - unfold AtCell. rewrite Same. exact (@load_store_word (dmem d) (cell G 128 k) v).
  - intros i w I Diff Old. unfold AtCell. rewrite Same.
    change (load 8 (X64.store 8 (dmem d) (offset (headerBase G 128) (8*k)) (U v))
      (offset (headerBase G 128) (8*i)) = Some (U w)).
    rewrite (@store_preserves_other_array_word (dmem d) (headerBase G 128) k i v)
      by (unfold wordModulus; lia).
    exact Old.
Qed.

Record FourCells G d ls zero sort : Prop := {
  fc_list : AtCell G d 52 ls;
  fc_zero : AtCell G d 53 zero;
  fc_sort : AtCell G d 54 sort;
  fc_count : AtCell G d 0 (W 1)
}.

Lemma four_cells G x a b c d ls zero sort :
  CellChange G x 52 ls a -> CellChange G a 53 zero b ->
  CellChange G b 54 sort c -> CellChange G c 0 (W 1) d ->
  FourCells G d ls zero sort.
Proof.
  intros [A _] [B KeepB] [C KeepC] [D KeepD].
  constructor.
  - exact (KeepD 52%nat _ ltac:(lia) ltac:(lia)
      (KeepC 52%nat _ ltac:(lia) ltac:(lia)
        (KeepB 52%nat _ ltac:(lia) ltac:(lia) A))).
  - exact (KeepD 53%nat _ ltac:(lia) ltac:(lia) (KeepC 53%nat _ ltac:(lia) ltac:(lia) B)).
  - exact (KeepD 54%nat _ ltac:(lia) ltac:(lia) C).
  - exact D.
Qed.

Lemma move_cells G d t ls zero sort :
  dmem t = dmem d -> FourCells G d ls zero sort -> FourCells G t ls zero sort.
Proof.
  intros Same [A B C D]. constructor; unfold AtCell; rewrite Same.
  - exact A.
  - exact B.
  - exact C.
  - exact D.
Qed.

Record CellEffect b G m d k v t : Prop := {
  ce_own : CellOwned G d k;
  ce_memory : MemRel G (update m k v) (dmem t);
  ce_image : LoadedImage (checkerImage b) (dmem t);
  ce_pres : Pres G (frameTop d 5) (dmem d) (dmem t);
  ce_slots : forall i w, (i <= 5)%nat -> NameSlot d i w -> NameSlot t i w;
  ce_change : CellChange G d k v t
}.

Theorem write_cell b G m d k v t :
  LayoutOk G -> layoutTable G = checkerTable -> LayoutApart (checkerImage b) G ->
  FrameBounds G d 5 -> MemRel G m (dmem d) -> LoadedImage (checkerImage b) (dmem d) ->
  room m -> (k <= 54)%nat ->
  dmem t = dmem (heapWrite G d 128 k v) -> regs t RSP = regs d RSP ->
  CellEffect b G m d k v t.
Proof.
  intros Layout Table Apart Bounds M Loaded Room K Same SP.
  assert (Fit : (k < List.length (AguaL.words m (AguaL.tier0 128)))%nat).
  { unfold room in Room. lia. }
  pose proof (proj1 reserved_location) as Dom. rewrite <- Table in Dom.
  pose proof (cell_region G m d 128 k Layout M Dom Fit) as Region.
  pose proof (proj2 (@table_pos64_bounds _ _ Dom)) as Index.
  constructor.
  - exact (cell_owned G m d 128 k M Dom Fit).
  - rewrite Same. exact (cell_memory G m d 128 k v Layout M Dom Fit).
  - rewrite Same. intros q val Cell. transitivity (dmem d q); [|exact (Loaded q val Cell)].
    apply (frame_memory (cell_frame G d 128 k v) q). intro Hit.
    assert (A : InArrays G (Z.to_nat (U q))).
    { exists (pos64 (layoutTable G) (AguaL.tier0 128)). exact (conj Index (Region q Hit)). }
    pose proof (Apart _ (or_intror (or_intror A))) as Absent.
    rewrite address_coordinate, Cell in Absent. discriminate.
  - rewrite Same.
    eapply pres_of_memory_frame with (d:=d) (u:=heapWrite G d 128 k v)
      (B:=region (cell G 128 k) 8).
    + apply store_ownership.
    + exact (cell_frame G d 128 k v).
    + intros q Hit. exact (@array_addresses_writable G _ _ (frameTop d 5) q Index Region Hit).
  - intros i w I Old. unfold NameSlot. rewrite Same, SP.
    rewrite (@frame_load _ _ _ _ 8 (cell_frame G d 128 k v)); [exact Old|].
    intros j J. rewrite offset_add, <- (address_coordinate (regs d RSP)), address_offset.
    eapply array_addresses_stack_safe; [exact Layout|exact Index|exact Region|].
    unfold FrameBounds, frameTop in Bounds. unfold InStack. lia.
  - exact (cell_change G d k v t K Same).
Qed.

End X64RomPublishCell.
