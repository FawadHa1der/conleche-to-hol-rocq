(** Connect actual checked stores to the source finite-array representation,
    retaining descriptors through explicit byte separation. These facts are
    the heap component of command simulation, not assumed execution effects. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64Frames X64RegFrame X64FullFrame X64ByteStore X64StoreValues
  AguaL AguaLCompileExpr AguaLHeapView AguaLArrayMemory AguaLArrayWrites AguaLPackedWrites AguaLStoreSuffix
  AguaLBceFacts AguaLBceState.
Import ListNotations X64Words X64 X64Memory X64Frames X64RegFrame X64FullFrame X64ByteStore X64StoreValues
  AguaLCompileExpr AguaLHeapView AguaLArrayMemory AguaLArrayWrites AguaLPackedWrites AguaLStoreSuffix AguaLBceFacts AguaLBceState.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLHeapWrites.
Lemma target_byte bp i : targetWord ByteStore bp i=W (U bp+U i).
Proof. unfold targetWord; cbn [scaleOf scaleZ]; rewrite Z.mul_1_l; reflexivity. Qed.
Lemma target_word bp i : targetWord WordStore bp i=W (U bp+8*U i).
Proof. reflexivity. Qed.
Lemma target_packed bp i : targetWord PackedStore bp i=W (U bp+4*U i).
Proof. reflexivity. Qed.
Lemma stored_scratch k bp d t : StoreOutcome k bp d t ->
  Frame (region (targetWord k bp (regs d RAX)) (width k)) d t.
Proof.
  intros [F Mem Base]; constructor; [|exact (full_memory F)|exact (full_zmms F)].
  intros r Not; apply (full_regs F); unfold oneReg; intro Eq; apply Not; subst r; unfold scratch; auto.
Qed.
Lemma tierEq_self a : AguaL.tierEq a a=true.
Proof. destruct a as [n b]; change (Nat.eqb n n && Bool.eqb b b=true); rewrite Nat.eqb_refl; destruct b; reflexivity. Qed.
Theorem byteFacts_heap_congr ctx w l l' d a : AguaL.bytes (AguaL.heap l') a=AguaL.bytes (AguaL.heap l) a ->
  ByteFacts ctx w l d a -> ByteFacts ctx w l' d a.
Proof. intros Eq [Fit Len Base Data]; constructor; rewrite ?Eq; assumption. Qed.
Theorem wordFacts_heap_congr ctx w l l' d a : AguaL.words (AguaL.heap l') a=AguaL.words (AguaL.heap l) a ->
  WordFacts ctx w l d a -> WordFacts ctx w l' d a.
Proof. intros Eq [Fit Len Half Base Data]; constructor; rewrite ?Eq; assumption. Qed.
Theorem byteFacts_stored ctx w l d t a i v : ByteFacts ctx w l d a ->
  regs d RAX=i -> regs d RDX=v -> 0<=U i<Z.of_nat (List.length (AguaL.bytes (AguaL.heap l) a)) ->
  StoreOutcome ByteStore (byteBase w a) d t ->
  wordSafe (region (targetWord ByteStore (byteBase w a) i) 1) (descriptor d (bytesLength ctx a)) ->
  wordSafe (region (targetWord ByteStore (byteBase w a) i) 1) (descriptor d (bytesBase ctx a)) ->
  ByteFacts ctx w (AguaL.setHeap l (AguaL.set8 (AguaL.heap l) a i v)) t a.
Proof.
  intros B AX DX Index Store LenSafe BaseSafe; destruct B as [Fit Len Base Data].
  pose proof (stored_scratch Store) as Frame; rewrite AX in Frame.
  assert (Array : AguaL.bytes (AguaL.heap (AguaL.setHeap l (AguaL.set8 (AguaL.heap l) a i v))) a=
    AguaL.setZ (AguaL.bytes (AguaL.heap l) a) (U i) (B (U v))).
  { cbn [AguaL.setHeap AguaL.heap AguaL.set8 AguaL.bytes]; rewrite Nat.eqb_refl; reflexivity. }
  constructor.
  - rewrite Array,setZ_length; exact Fit.
  - rewrite Array,setZ_length,(descriptor_read_frame Frame LenSafe); exact Len.
  - rewrite (descriptor_read_frame Frame BaseSafe); exact Base.
  - rewrite Array,(stored_contents Store),AX,DX,target_byte.
    rewrite <-store_one_mod; rewrite <-UB_B.
    apply byte_array_write; [lia|exact Index|exact Data].
Qed.
Theorem wordFacts_stored ctx w l d t a i v : WordFacts ctx w l d a ->
  regs d RAX=i -> regs d RDX=v -> 0<=U i<Z.of_nat (List.length (AguaL.words (AguaL.heap l) a)) ->
  StoreOutcome WordStore (wordBase w a) d t ->
  wordSafe (region (targetWord WordStore (wordBase w a) i) 8) (descriptor d (wordsLength ctx a)) ->
  wordSafe (region (targetWord WordStore (wordBase w a) i) 8) (descriptor d (halvesLength ctx a)) ->
  wordSafe (region (targetWord WordStore (wordBase w a) i) 8) (descriptor d (wordsBase ctx a)) ->
  WordFacts ctx w (AguaL.setHeap l (AguaL.set64 (AguaL.heap l) a i v)) t a.
Proof.
  intros Words AX DX Index Store LenSafe HalfSafe BaseSafe; destruct Words as [Fit Len Half Base Data].
  pose proof (stored_scratch Store) as Frame; rewrite AX in Frame.
  assert (Array : AguaL.words (AguaL.heap (AguaL.setHeap l (AguaL.set64 (AguaL.heap l) a i v))) a=
    AguaL.setZ (AguaL.words (AguaL.heap l) a) (U i) v).
  { cbn [AguaL.setHeap AguaL.heap AguaL.set64 AguaL.words]; rewrite tierEq_self; reflexivity. }
  constructor.
  - rewrite Array,setZ_length; exact Fit.
  - rewrite Array,setZ_length,(descriptor_read_frame Frame LenSafe); exact Len.
  - rewrite Array,setZ_length,(descriptor_read_frame Frame HalfSafe); exact Half.
  - rewrite (descriptor_read_frame Frame BaseSafe); exact Base.
  - rewrite Array,(stored_contents Store),AX,DX,target_word; apply word_array_write; assumption.
Qed.
Lemma half_index_unsigned i : U (W (U i/2))=U i/2.
Proof.
  rewrite U_W,Z.mod_small; [reflexivity|]. pose proof (U_range i); split; [apply Z.div_pos; lia|].
  apply Z.div_lt_upper_bound; unfold wordModulus in *; lia.
Qed.
Theorem packedFacts_stored ctx w l d t a i v old : WordFacts ctx w l d a ->
  regs d RAX=i -> regs d RDX=v -> AguaL.getZ (AguaL.words (AguaL.heap l) a) (U i/2)=Some old ->
  StoreOutcome PackedStore (wordBase w a) d t ->
  wordSafe (region (targetWord PackedStore (wordBase w a) i) 4) (descriptor d (wordsLength ctx a)) ->
  wordSafe (region (targetWord PackedStore (wordBase w a) i) 4) (descriptor d (halvesLength ctx a)) ->
  wordSafe (region (targetWord PackedStore (wordBase w a) i) 4) (descriptor d (wordsBase ctx a)) ->
  WordFacts ctx w (AguaL.setHeap l (AguaL.set32 (AguaL.heap l) a i v)) t a.
Proof.
  intros Words AX DX Old Store LenSafe HalfSafe BaseSafe; destruct Words as [Fit Len Half Base Data].
  pose proof (stored_scratch Store) as Frame; rewrite AX in Frame.
  assert (Array : AguaL.words (AguaL.heap (AguaL.setHeap l (AguaL.set32 (AguaL.heap l) a i v))) a=
    AguaL.setZ (AguaL.words (AguaL.heap l) a) (U i/2) (AguaL.setHalf32 old i v)).
  { cbn [AguaL.setHeap AguaL.heap AguaL.set32 AguaL.set64 AguaL.words]; rewrite tierEq_self,half_index_unsigned.
    unfold AguaL.getD; rewrite Old; reflexivity. }
  constructor.
  - rewrite Array,setZ_length; exact Fit.
  - rewrite Array,setZ_length,(descriptor_read_frame Frame LenSafe); exact Len.
  - rewrite Array,setZ_length,(descriptor_read_frame Frame HalfSafe); exact Half.
  - rewrite (descriptor_read_frame Frame BaseSafe); exact Base.
  - rewrite Array,(stored_contents Store),AX,DX,target_packed; apply packed_array_write; assumption.
Qed.
Print Assumptions byteFacts_stored.
Print Assumptions packedFacts_stored.
End AguaLHeapWrites.
