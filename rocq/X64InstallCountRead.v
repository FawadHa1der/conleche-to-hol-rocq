(** Array 67 belongs to the descriptor at position 118. Derive the
    two descriptor words and the loaded count from the represented
    heap, even after all earlier calls and the RAX spill. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64PresizeReads
  AguaL AguaLTable AguaLTableFacts AguaLHeapView AguaLCompilerLeaf
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState
  AguaLAbiLayout AguaLAbiBinaryValues AguaCheckerTable.
Import ListNotations X64Words X64 X64Memory X64PresizeReads
  AguaLTable AguaLTableFacts AguaLHeapView AguaLCompilerLeaf
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState
  AguaLAbiLayout AguaLAbiBinaryValues.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64InstallCountRead.

Definition countLen m := AguaL.len64 m (AguaL.tier0 67).
Definition countLoad m := AguaL.ld64 m (AguaL.tier0 67) (W 0).
Definition firstWord m := hd (W 0) (AguaL.words m (AguaL.tier0 67)).

Lemma count_location :
  dom64 checkerTable (AguaL.tier0 67) = true /\
  AguaLTable.len64 checkerTable (AguaL.tier0 67) = 2424 /\
  base64 checkerTable (AguaL.tier0 67) = 960 /\
  pos64 checkerTable (AguaL.tier0 67) = 118%nat /\
  abiSizeZ checkerTable (wAt checkerTable 118) = 4294967296.
Proof. vm_compute. repeat split; reflexivity. Qed.

Local Opaque checkerTable load abiWords.
Lemma checked_count_size G m d :
  LayoutOk G -> layoutTable G = checkerTable -> MemRel G m (dmem d) ->
  U (countLen m) = Z.of_nat (List.length (AguaL.words m (AguaL.tier0 67))).
Proof.
  intros Layout Table Mem.
  pose proof (proj1 count_location) as Dom. rewrite <- Table in Dom.
  destruct (@table_pos64_bounds _ _ Dom) as [Low High].
  pose proof (@layout_word_end G _ Layout Low High) as End.
  unfold countLen, AguaL.len64. rewrite U_W. apply Z.mod_small.
  rewrite (mem_size64 Mem _ Dom). lia.
Qed.

(** The concrete ABI rules out the empty-array branch. Its length is
    fixed by the layout, independently of the heap returned by the call. *)
Lemma abi_count_size base ip ni pp np m d :
  let G := abiLayout checkerTable base ip ni pp np in
  MemRel G m (dmem d) ->
  Z.of_nat (List.length (AguaL.words m (AguaL.tier0 67))) = 4294967296.
Proof.
  intros G Mem. destruct count_location as [Dom [_ [_ [Pos Size]]]].
  change (dom64 (layoutTable G) (AguaL.tier0 67) = true) in Dom.
  change (pos64 (layoutTable G) (AguaL.tier0 67) = 118%nat) in Pos.
  rewrite (mem_size64 Mem _ Dom), Pos.
  unfold G. rewrite (@abi_layout_word_size checkerTable base ip ni pp np 118 ltac:(lia)).
  rewrite <- abi_size_binary. exact Size.
Qed.

Record CountMetadata G m d : Prop := {
  cm_length : load 8 (dmem d) (addr d (slot R15 2424)) = Some (U (countLen m));
  cm_size : U (countLen m) = Z.of_nat (List.length (AguaL.words m (AguaL.tier0 67)));
  cm_base : load 8 (dmem d) (addr d (slot R15 960)) = Some (U (headerBase G 67));
  cm_empty : U (countLen m) = 0 -> countLoad m = AguaL.Error AguaL.OutOfBounds;
  cm_full : 0 < U (countLen m) ->
    countLoad m = AguaL.Ok (firstWord m) /\
    load 8 (dmem d) (headerBase G 67) = Some (U (firstWord m))
}.

Theorem count_metadata G m d :
  LayoutOk G -> layoutTable G = checkerTable -> MemRel G m (dmem d) ->
  U (regs d R15) = Z.of_nat (tableAddress G) ->
  CountMetadata G m d.
Proof.
  intros Layout Table Mem Reg. destruct count_location as [Dom [Len [Loc _]]].
  rewrite <- Table in Dom, Len, Loc.
  pose proof (checked_count_size G m d Layout Table Mem) as Size.
  pose proof (proj2 (@table_pos64_bounds _ _ Dom)) as Bound.
  constructor.
  - change (load 8 (dmem d) (descriptor d 2424) = Some (U (countLen m))).
    rewrite (@descriptor_table_cell G d 2424 Reg), <- Len.
    unfold countLen, AguaL.len64. rewrite (mem_size64 Mem _ Dom).
    exact (mem_length Mem Bound).
  - exact Size.
  - change (load 8 (dmem d) (descriptor d 960) = Some (U (headerBase G 67))).
    rewrite (@descriptor_table_cell G d 960 Reg), <- Loc.
    exact (mem_base Mem Bound).
  - rewrite Size. intro Empty. unfold countLoad, AguaL.ld64.
    destruct (AguaL.words m (AguaL.tier0 67)); [reflexivity|cbn [List.length] in Empty; lia].
  - rewrite Size. intro Pos.
    assert (Read : nth_error (AguaL.words m (AguaL.tier0 67)) 0 = Some (firstWord m)).
    { unfold firstWord. destruct (AguaL.words m (AguaL.tier0 67));
        [cbn [List.length] in Pos; lia|reflexivity]. }
    split.
    + unfold countLoad, AguaL.ld64, firstWord.
      destruct (AguaL.words m (AguaL.tier0 67)); [cbn [List.length] in Pos; lia|reflexivity].
    + pose proof (mem_get64 Mem _ Dom 0 Read) as Word.
      rewrite Nat.mul_0_r, Nat.add_0_r in Word. exact Word.
Qed.
End X64InstallCountRead.
