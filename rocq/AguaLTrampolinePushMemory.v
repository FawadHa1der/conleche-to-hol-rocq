(** The external-stack PUSH prefix establishes its three saved words and
    preserves the fourth, the original return address. All writes stay in
    the 24 bytes below the original stack pointer. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64MemoryOwnership X64Frames X64CallHoare
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLTrampolinePush AguaLTrampolineSaved.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64MemoryOwnership X64Frames X64CallHoare
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLTrampolinePush AguaLTrampolineSaved.
Set Implicit Arguments.
Module AguaLTrampolinePushMemory.
Definition pushedMemory m a table fuel frame := store 8
  (store 8 (store 8 m (offset a (8*2)) (U frame)) (offset a (8*1)) (U fuel)) (offset a (8*0)) (U table).
Lemma pushed_memory_values m base table fuel frame target : load 8 m (address (base+24))=Some (U target) ->
  WordsAt (pushedMemory m (address base) table fuel frame) base [table;fuel;frame;target].
Proof.
  intros Return j J; change (j<4)%nat in J; rewrite <-address_offset.
  destruct j as [|[|[|[|j]]]]; try lia; unfold pushedMemory; cbn [nth].
  all: repeat first [rewrite store_preserves_other_array_word by (unfold wordModulus; lia)|rewrite load_store_word]; try reflexivity.
  rewrite address_offset; exact Return.
Qed.
Lemma pushed_memory_outside m a table fuel frame q : ~region a 24 q -> pushedMemory m a table fuel frame q=m q.
Proof.
  intro Outside; unfold pushedMemory; rewrite !store_word_frame; [reflexivity| | |]; intros b B Eq; apply Outside;
    [exists (8*2+b)%nat|exists (8*1+b)%nat|exists (8*0+b)%nat]; split; try lia; rewrite <-offset_add; exact Eq.
Qed.
Theorem push_owned_external d sp : U (regs d RSP)=Z.of_nat sp -> (24<=sp)%nat ->
  (forall x,(sp-24<=x<sp)%nat -> Owned (dmem d) (address x)) -> PushOwned d.
Proof.
  intros SP Room Owned; destruct (@push_coordinates d sp SP Room) as [A0 [A1 [A2 _]]].
  unfold PushOwned; rewrite A0,A1,A2; split; [|split]; apply load_owned; intros b B; rewrite address_offset; apply Owned; lia.
Qed.
Theorem pushed_memory d sp : U (regs d RSP)=Z.of_nat sp -> (24<=sp)%nat ->
  dmem (pushedState d)=pushedMemory (dmem d) (address (sp-24)) (regs d RDI) (regs d R14) (regs d RBP).
Proof.
  intros SP Room; destruct (@push_coordinates d sp SP Room) as [A0 [A1 [A2 _]]].
  change (store 8 (store 8 (store 8 (dmem d) (callSP d) (U (regs d RBP))) (callSP (pushOne d)) (U (regs d R14)))
    (callSP (pushTwo d)) (U (regs d RDI))=pushedMemory (dmem d) (address (sp-24)) (regs d RDI) (regs d R14) (regs d RBP)).
  rewrite A0,A1,A2; unfold pushedMemory; rewrite !address_offset.
  replace (sp-24+8*2)%nat with (sp-8)%nat by lia; replace (sp-24+8*1)%nat with (sp-16)%nat by lia; rewrite Nat.add_0_r; reflexivity.
Qed.
Theorem pushed_stack_words d sp target : U (regs d RSP)=Z.of_nat sp -> (24<=sp)%nat ->
  load 8 (dmem d) (address sp)=Some (U target) ->
  WordsAt (dmem (pushedState d)) (sp-24) [regs d RDI;regs d R14;regs d RBP;target].
Proof.
  intros SP Room Return; rewrite (@pushed_memory d sp SP Room); apply pushed_memory_values.
  replace (sp-24+24)%nat with sp by lia; exact Return.
Qed.
Print Assumptions pushed_stack_words.
End AguaLTrampolinePushMemory.
