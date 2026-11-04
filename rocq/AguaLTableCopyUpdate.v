(** A copy's complete array-content result and concrete write frame restore
    its selected descriptor view, then the entire finite compiler table. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import X64 X64Frames X64FullFrame AguaL AguaLBceFacts AguaLCompileContext AguaLHeapView AguaLWordArrays
  AguaLWordHeapStore AguaLTableState AguaLTableWordUpdate AguaLHeapUpdateDomains AguaLHeapWriteRegions AguaLCopyRegions.
Import ListNotations X64 X64Frames X64FullFrame AguaLBceFacts AguaLCompileContext AguaLHeapView AguaLWordArrays
  AguaLWordHeapStore AguaLTableState AguaLTableWordUpdate AguaLHeapUpdateDomains AguaLHeapWriteRegions AguaLCopyRegions.
Set Implicit Arguments.
Module AguaLTableCopyUpdate.
Theorem word_facts_replaced ctx w l l' d u a A B : WordFacts ctx w l d a -> SameSizes l l' ->
  WordArraysAt (wordBase w) (AguaL.heap l') (dmem u) -> FullFrame A B d u -> ~A R15 ->
  wordSafe B (descriptor d (AguaLCompileExpr.AguaLCompileExpr.wordsLength ctx a)) ->
  wordSafe B (descriptor d (AguaLCompileExpr.AguaLCompileExpr.halvesLength ctx a)) ->
  wordSafe B (descriptor d (AguaLCompileExpr.AguaLCompileExpr.wordsBase ctx a)) -> WordFacts ctx w l' u a.
Proof.
  intros Facts Sizes Arrays Frame Free Len Half Base; constructor.
  - rewrite (proj2 Sizes a); exact (wordLengthFits Facts).
  - rewrite (descriptor_read_full_frame Frame Free Len),(proj2 Sizes a); exact (wordLengthReads Facts).
  - rewrite (descriptor_read_full_frame Frame Free Half),(proj2 Sizes a); exact (halfLengthReads Facts).
  - rewrite (descriptor_read_full_frame Frame Free Base); exact (wordBaseReads Facts).
  - apply Arrays.
Qed.
Theorem table_copy_update c t w l l' d u a A Temp Written : TableState c t w l d ->
  AguaLTable.AguaLTable.dom64 t a=true -> TableSafe c t w l d Temp -> WordWriteRegion c t w l d a Written ->
  SameSizes l l' -> WordHeapUpdate (AguaL.heap l) (AguaL.heap l') a ->
  WordArraysAt (wordBase w) (AguaL.heap l') (dmem u) -> FullFrame A (union Temp Written) d u -> ~A R15 ->
  TableState c t w l' u.
Proof.
  intros Table Dom Safe Write Sizes Source Arrays Frame Free.
  eapply table_word_update; [exact Table|apply word_rest_union; [exact Safe|exact (write_region_rest Write)]|exact Frame|exact Free|exact Source|].
  destruct (safe_table_words Safe a Dom) as [Len [Half [Base _]]].
  eapply word_facts_replaced; [exact (table_words Table a Dom)|exact Sizes|exact Arrays|exact Frame|exact Free| | |].
  - intros i I [Q|Q]; [exact (Len i I Q)|exact (write_region_length Write I Q)].
  - intros i I [Q|Q]; [exact (Half i I Q)|exact (write_region_half Write I Q)].
  - intros i I [Q|Q]; [exact (Base i I Q)|exact (write_region_base Write I Q)].
Qed.
Print Assumptions table_copy_update.
End AguaLTableCopyUpdate.
