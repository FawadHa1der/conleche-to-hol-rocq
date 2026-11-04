(** Byte-array and ROM copy sources inherit separation and nonwrapping
    endpoints from the same table, memory and address-layout invariants. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64Frames AguaL AguaLCompileExpr AguaLCompileContext
  AguaLHeapView AguaLRomRead AguaLTable AguaLTableState AguaLCompilerWF AguaLRomTable AguaLDeclaredHeap AguaLTableWordUpdate
  AguaLTierWordCommand AguaLCompiledTierState AguaLWriteSeparation AguaLCopySharedGeometry AguaLCopyByteArrays AguaLAddressLayout.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64Frames AguaLCompileExpr AguaLCompileContext
  AguaLHeapView AguaLRomRead AguaLTable AguaLTableState AguaLCompilerWF AguaLRomTable AguaLDeclaredHeap AguaLTableWordUpdate
  AguaLTierWordCommand AguaLCompiledTierState AguaLWriteSeparation AguaLCopySharedGeometry AguaLCopyByteArrays AguaLAddressLayout.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLCopyByteGeometry.
Lemma source_safe_contents ctx w l d s A : SourceSafe ctx w l d s A ->
  bytesSafe A (AguaL.src8 (AguaL.heap l) s) (sourceBaseWord ctx w d s).
Proof. destruct s; cbn [SourceSafe AguaL.src8 sourceBaseWord]; [intros [_ [_ Safe]]; exact Safe|auto]. Qed.
Lemma word_rest_source c t w l d a B s : tab c=projectTable t -> WordRestSafe c t w l d a B -> byteSourceWF t s=true ->
  SourceSafe (exprContext c) w l d s B.
Proof.
  intros Table Rest WF; destruct s; cbn [byteSourceWF SourceSafe] in *; [apply (word_rest_bytes Rest),WF|].
  apply andb_true_iff in WF; eapply table_rom_safe; [exact Table|exact (word_rest_rom Rest)|exact (proj1 WF)].
Qed.
Theorem shared_byte_word_separation c t w l d s : TableState c t w l d -> DeclaredHeap t (AguaL.heap l) ->
  WriteSeparation c t w l d -> byteSourceWF t s=true ->
  BytesWordsSeparated (wordBase w) (AguaL.heap l) (AguaL.src8 (AguaL.heap l) s) (sourceBaseWord (exprContext c) w d s).
Proof.
  intros Table Domain Separate WF a i j I J k K Eq.
  pose proof (@nonempty_word_declared t (AguaL.heap l) a i Domain I) as Dom.
  pose proof (@word_index_unsigned _ _ _ _ a i (table_words Table a Dom) I) as Index.
  destruct (selected_tier a) as [n [value E]]; subst a.
  destruct (separated_tiers Separate n value Dom (W (Z.of_nat i)) ltac:(rewrite Index; lia)) as [_ [Rest _]].
  pose proof (@word_rest_source c t w l d _ _ s (table_projection Table) Rest WF) as Source.
  pose proof (@source_safe_contents _ _ _ _ _ _ Source) as Safe; apply (Safe j J).
  exists k; split; [exact K|]; unfold tierWordRegion; rewrite Index; unfold offset in Eq; rewrite Nat2Z.inj_mul in Eq; exact (eq_sym Eq).
Qed.
Lemma rom_index_bound xs ys : (romIdx xs ys<=List.length ys)%nat.
Proof. induction ys as [|y ys IH]; cbn [romIdx List.length]; [lia|destruct (bytePrefix xs (y::ys)); lia]. Qed.
Theorem source_address_extent c t w l d s : tab c=projectTable t -> AddressLayout t w l d -> byteSourceWF t s=true ->
  U (sourceBaseWord (exprContext c) w d s)+Z.of_nat (List.length (AguaL.src8 (AguaL.heap l) s))<wordModulus.
Proof.
  intros Table Layout WF; destruct s as [a|xs]; cbn [byteSourceWF sourceBaseWord AguaL.src8] in *.
  - exact (address_bytes Layout a WF).
  - apply andb_true_iff in WF; destruct WF as [Prefix _].
    rewrite (@rom_descriptor_offset c t d xs Table); unfold offset.
    pose proof (@rom_index_bound xs (AguaLTable.rom t)) as Index.
    pose proof (@bytePrefix_length xs _ Prefix) as Size; rewrite length_skipn in Size.
    pose proof (address_rom Layout) as Extent; pose proof (U_range (descriptor d (AguaLTable.romBase t))).
    rewrite U_W,Z.mod_small by lia; lia.
Qed.
Theorem source_copy_endpoint c t w l d s index count : tab c=projectTable t -> AddressLayout t w l d ->
  byteSourceWF t s=true -> U index+U count<=sourceLength l s ->
  U (bytePointer (sourceBaseWord (exprContext c) w d s) index)+U count<wordModulus.
Proof.
  intros Table Layout WF Bound; eapply byte_copy_endpoint; [eapply source_address_extent; eauto|exact Bound].
Qed.
Print Assumptions shared_byte_word_separation.
Print Assumptions source_copy_endpoint.
End AguaLCopyByteGeometry.
