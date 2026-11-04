(** Protected-memory posts preserve every physical descriptor, including
    positions not mentioned by the current source expression. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames AguaLTable AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalRegions AguaLPhysicalGlobalRegions AguaLProtectedMemory.
Import X64Words X64 X64Memory X64MemoryFrames AguaLTable AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalRegions AguaLPhysicalGlobalRegions AguaLProtectedMemory.
Set Implicit Arguments.
Module AguaLPhysicalDescriptorPost.
Lemma descriptor_preserved G top m m' x : LayoutOk G -> Pres G top m m' -> (top<=stackHigh G)%nat ->
  InDescriptor G x -> m' (address x)=m (address x).
Proof.
  intros L Pres Top Desc; assert (Tab:InTable G x).
  { unfold InDescriptor,InTable,tableEnd,globalStart,resultStart in *; lia. }
  apply (pres_same Pres); [eapply table_address_bound; eauto| | | |].
  - intros [Lo Hi]; apply (@layout_table_stack G L x Tab); unfold InStack; lia.
  - exact (@layout_table_array G L x Tab).
  - unfold InDescriptor,InResult,resultStart in *; lia.
  - unfold InDescriptor,InGlobal,globalStart,resultStart in *; lia.
Qed.
Lemma descriptor_load_preserved G top m m' x : LayoutOk G -> Pres G top m m' -> (top<=stackHigh G)%nat ->
  (forall i,(i<8)%nat -> InDescriptor G (x+i)) -> load 8 m' (address x)=load 8 m (address x).
Proof. intros L Pres Top Desc; apply load_ext; intros i I; rewrite address_offset; eapply descriptor_preserved; eauto. Qed.
Lemma limit_preserved G top m m' : LayoutOk G -> Pres G top m m' -> (top<=stackHigh G)%nat ->
  load 8 m' (tableCell G 8)=load 8 m (tableCell G 8).
Proof.
  intros L Pres Top; replace (tableCell G 8) with (address (tableAddress G+8)) by (unfold tableCell,address; rewrite Nat2Z.inj_add; reflexivity).
  eapply descriptor_load_preserved; [exact L|exact Pres|exact Top|intros i I; unfold InDescriptor,descriptorEnd; lia].
Qed.
Lemma base_preserved G top m m' p : LayoutOk G -> Pres G top m m' -> (top<=stackHigh G)%nat ->
  (p<nb (layoutTable G)+nw (layoutTable G))%nat ->
  load 8 m' (tableCell G (dbase (layoutTable G) p))=load 8 m (tableCell G (dbase (layoutTable G) p)).
Proof.
  intros L Pres Top P; rewrite base_cell; eapply descriptor_load_preserved; [exact L|exact Pres|exact Top|].
  intros i I; split; [unfold baseAddress; lia|apply base_cell_descriptor; assumption].
Qed.
Lemma length_preserved G top m m' p : LayoutOk G -> Pres G top m m' -> (top<=stackHigh G)%nat ->
  (p<nb (layoutTable G)+nw (layoutTable G))%nat ->
  load 8 m' (tableCell G (dlen (layoutTable G) p))=load 8 m (tableCell G (dlen (layoutTable G) p)).
Proof.
  intros L Pres Top P; rewrite length_cell; eapply descriptor_load_preserved; [exact L|exact Pres|exact Top|].
  intros i I; split; [unfold lengthAddress; lia|apply length_cell_descriptor; assumption].
Qed.
Lemma halves_preserved G top m m' p : LayoutOk G -> Pres G top m m' -> (top<=stackHigh G)%nat ->
  (p<nb (layoutTable G)+nw (layoutTable G))%nat ->
  load 8 m' (tableCell G (dlen32 (layoutTable G) p))=load 8 m (tableCell G (dlen32 (layoutTable G) p)).
Proof.
  intros L Pres Top P; rewrite halves_cell; eapply descriptor_load_preserved; [exact L|exact Pres|exact Top|].
  intros i I; split; [unfold halvesAddress; lia|apply halves_cell_descriptor; assumption].
Qed.
Print Assumptions descriptor_preserved.
Print Assumptions limit_preserved.
End AguaLPhysicalDescriptorPost.
