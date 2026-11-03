(** Source word-array update from optimized stores with arbitrary scratch
    pools. Descriptor preservation uses physical separation and R15 stability. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64Frames X64FullFrame
  AguaL AguaLCompilerLeaf AguaLCompileExpr AguaLHeapView AguaLArrayMemory AguaLArrayWrites
  AguaLHeapWrites AguaLWordStorePrimitive AguaLBceState.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64Frames X64FullFrame
  AguaLCompilerLeaf AguaLCompileExpr AguaLHeapView AguaLArrayMemory AguaLArrayWrites
  AguaLHeapWrites AguaLWordStorePrimitive AguaLBceState.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLWordHeapStore.
Lemma descriptor_full_frame A B d t off : FullFrame A B d t -> ~A R15 -> descriptor t off=descriptor d off.
Proof. intros F T; unfold descriptor,addr,slot; cbn [base index displacement]; rewrite (full_regs F R15 T); reflexivity. Qed.
Lemma descriptor_read_full_frame A B d t off : FullFrame A B d t -> ~A R15 -> wordSafe B (descriptor d off) ->
  load 8 (dmem t) (descriptor t off)=load 8 (dmem d) (descriptor d off).
Proof.
  intros F T Safe; rewrite (descriptor_full_frame off F T); apply load_ext.
  intros i I; apply (full_memory F),Safe,I.
Qed.
Theorem wordFacts_full_stored ctx w l d t a i v A : WordFacts ctx w l d a -> ~A R15 ->
  0<=U i<Z.of_nat (List.length (AguaL.words (AguaL.heap l) a)) ->
  WordStoreResult A d (W (U (wordBase w a)+8*U i)) v t ->
  wordSafe (region (W (U (wordBase w a)+8*U i)) 8) (descriptor d (wordsLength ctx a)) ->
  wordSafe (region (W (U (wordBase w a)+8*U i)) 8) (descriptor d (halvesLength ctx a)) ->
  wordSafe (region (W (U (wordBase w a)+8*U i)) 8) (descriptor d (wordsBase ctx a)) ->
  WordFacts ctx w (AguaL.setHeap l (AguaL.set64 (AguaL.heap l) a i v)) t a.
Proof.
  intros Words T Index Store LenSafe HalfSafe BaseSafe; destruct Words as [Fit Len Half Base Data].
  assert (Array : AguaL.words (AguaL.heap (AguaL.setHeap l (AguaL.set64 (AguaL.heap l) a i v))) a=
    AguaL.setZ (AguaL.words (AguaL.heap l) a) (U i) v).
  { cbn [AguaL.setHeap AguaL.heap AguaL.set64 AguaL.words]; rewrite tierEq_self; reflexivity. }
  constructor.
  - rewrite Array,setZ_length; exact Fit.
  - rewrite Array,setZ_length,(descriptor_read_full_frame (word_store_frame Store) T LenSafe); exact Len.
  - rewrite Array,setZ_length,(descriptor_read_full_frame (word_store_frame Store) T HalfSafe); exact Half.
  - rewrite (descriptor_read_full_frame (word_store_frame Store) T BaseSafe); exact Base.
  - rewrite Array,(word_store_memory Store); apply word_array_write; assumption.
Qed.
Print Assumptions wordFacts_full_stored.
End AguaLWordHeapStore.
