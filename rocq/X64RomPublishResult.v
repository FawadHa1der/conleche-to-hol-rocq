(** Return to the word saved above the five locals. The frame includes
    the final guard spill, all four writes and the deallocation. The
    exact written words are visible in the post-return machine. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64RomPairFrame X64CodeOverlay
  X64InternalImage X64RomPublishSteps X64RomPublishCell X64RomPublishFrame
  AguaL AguaLReservedTail AguaLPhysicalLayout AguaLPhysicalMemory AguaLProtectedMemory
  AguaLStatementPost AguaLPhysicalFrame.
Import ListNotations X64Words X64 X64Memory X64RomPairFrame X64CodeOverlay
  X64InternalImage X64RomPublishSteps X64RomPublishCell X64RomPublishFrame
  AguaLReservedTail AguaLPhysicalLayout AguaLPhysicalMemory AguaLProtectedMemory
  AguaLStatementPost AguaLPhysicalFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64RomPublishResult.
Local Opaque load X64.store written.

Record Published b G m d ls zero ret final : Prop := {
  pub_pc : pc final = ret;
  pub_rax : regs (machine final) RAX = W 0;
  pub_memory : MemRel G (written m ls zero (regs d RAX)) (dmem (machine final));
  pub_image : LoadedImage (checkerImage b) (dmem (machine final));
  pub_space : Distance G (machine final) = 1073741760;
  pub_table : U (regs (machine final) R15) = Z.of_nat (tableAddress G);
  pub_fuel : regs (machine final) R14 = regs d R14;
  pub_post : TPost G 5 d (machine final);
  pub_cells : FourCells G (machine final) ls zero (regs d RAX);
  pub_source : publish m ls zero (regs d RAX) = AguaL.Ok ([W 0],written m ls zero (regs d RAX))
}.

Lemma release_post G t :
  LayoutOk G -> FrameBounds G t 5 -> TPost G 5 t (returned t).
Proof.
  intros Layout Bounds. constructor.
  - rewrite (returned_unsigned G t Layout Bounds). unfold frameTop.
    pose proof (U_range (regs t RSP)). lia.
  - apply returned_register; discriminate.
  - apply returned_register; discriminate.
  - rewrite returned_register by discriminate. apply Z.le_refl.
  - apply pres_unchanged. exact (returned_memory t).
Qed.

Lemma release_distance G t :
  LayoutOk G -> FrameBounds G t 5 -> Distance G t = 1073741712 ->
  Distance G (returned t) = 1073741760.
Proof.
  intros Layout Bounds Space. unfold Distance in Space |- *.
  rewrite (returned_unsigned G t Layout Bounds). lia.
Qed.

Theorem release_result b G m d ls zero ret t :
  LayoutOk G -> room m ->
  WriteFrame b G (written m ls zero (regs d RAX)) d ls zero ret t ->
  FourCells G t ls zero (regs d RAX) ->
  Published b G m d ls zero ret (State (returned t) ret).
Proof.
  intros Layout Room [M Image _ Bounds Space Table Fuel _ _ _ _ Post] Words.
  constructor.
  - reflexivity.
  - exact (returned_rax t).
  - cbn [machine]. rewrite returned_memory. exact M.
  - cbn [machine]. rewrite returned_memory. exact Image.
  - exact (release_distance G t Layout Bounds Space).
  - cbn [machine]. rewrite returned_register by discriminate. exact Table.
  - cbn [machine]. rewrite returned_register by discriminate. exact Fuel.
  - exact (@spost_trans_t G 5 d t (returned t) Post (release_post G t Layout Bounds)).
  - exact (move_cells G t (returned t) ls zero (regs d RAX) (returned_memory t) Words).
  - exact (publish_ok m ls zero (regs d RAX) Room).
Qed.

End X64RomPublishResult.
