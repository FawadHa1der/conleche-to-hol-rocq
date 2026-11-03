(** Sequential source copy64 is represented by the concrete memory-copy
    relation. Reads use the heap after earlier writes, including when both
    operands name the same array and their ranges overlap. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames AguaL
  AguaLArrayMemory AguaLBceState AguaLByteCommand AguaLCompilerRead AguaLWordArrays AguaLBulkCopyMemory.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames AguaLArrayMemory
  AguaLBceState AguaLByteCommand AguaLCompilerRead AguaLWordArrays AguaLBulkCopyMemory.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLCopyWordArrays.
Lemma index_next_unsigned i : U i+1<wordModulus -> U (add i (W 1))=U i+1.
Proof. intro Fit; rewrite add_unsigned; change (U (W 1)) with 1; apply Z.mod_small; pose proof (U_range i); lia. Qed.
Lemma wordPointer_next base i : U i+1<wordModulus ->
  wordPointer base (add i (W 1))=offset (wordPointer base i) 8.
Proof. intro Fit; unfold wordPointer,offset; rewrite index_next_unsigned by exact Fit; rewrite U_W,W_add_mod; f_equal; ring. Qed.
Lemma word_index_room h a i n : WordArraysFit h ->
  U i+Z.of_nat (Datatypes.S n)<=Z.of_nat (List.length (AguaL.words h a)) -> U i+1<wordModulus.
Proof. intros Fit Bound; specialize (Fit a); rewrite Nat2Z.inj_succ in Bound; unfold wordModulus in *; lia. Qed.
Lemma arrays_read_default bases h m a i : WordArraysAt bases h m ->
  U i<Z.of_nat (List.length (AguaL.words h a)) ->
  load 8 m (wordPointer (bases a) i)=Some (U (AguaL.getD (W 0) (AguaL.words h a) (U i))).
Proof.
  intros Arrays Index; destruct (getZ_exists_bound (AguaL.words h a) (i:=U i) ltac:(pose proof (U_range i); lia)) as [v E].
  unfold AguaL.getD; rewrite E; apply word_array_read with (xs:=AguaL.words h a); [apply Arrays|exact E].
Qed.
Theorem copy64_memory bases n h m da di sa si : WordArraysAt bases h m -> WordArraysFit h ->
  WordArraysSeparated bases h ->
  U di+Z.of_nat n<=Z.of_nat (List.length (AguaL.words h da)) ->
  U si+Z.of_nat n<=Z.of_nat (List.length (AguaL.words h sa)) ->
  exists final,CopyMemory Read64 8 n m (wordPointer (bases sa) si) (wordPointer (bases da) di) final /\
    WordArraysAt bases (AguaL.copy64 h da di sa si n) final.
Proof.
  revert h m di si; induction n as [|n IH]; intros h m di si Arrays Fit Sep Dest Source.
  - exists m; split; [constructor|exact Arrays].
  - assert (DB : U di<Z.of_nat (List.length (AguaL.words h da))) by (rewrite Nat2Z.inj_succ in Dest; lia).
    assert (SB : U si<Z.of_nat (List.length (AguaL.words h sa))) by (rewrite Nat2Z.inj_succ in Source; lia).
    pose proof (@word_index_room h da di n Fit Dest) as DI.
    pose proof (@word_index_room h sa si n Fit Source) as SI.
    pose (v:=AguaL.getD (W 0) (AguaL.words h sa) (U si)).
    pose (h':=AguaL.set64 h da di v).
    pose (m':=store 8 m (wordPointer (bases da) di) (U v)).
    assert (Arrays' : WordArraysAt bases h' m') by (apply arrays_word_store; assumption).
    assert (Fit' : WordArraysFit h') by (apply arrays_fit_set64,Fit).
    assert (Sep' : WordArraysSeparated bases h') by (apply arrays_separated_set64,Sep).
    assert (Dest' : U (add di (W 1))+Z.of_nat n<=Z.of_nat (List.length (AguaL.words h' da))).
    { unfold h'; rewrite size_set64,index_next_unsigned by exact DI; rewrite Nat2Z.inj_succ in Dest; lia. }
    assert (Source' : U (add si (W 1))+Z.of_nat n<=Z.of_nat (List.length (AguaL.words h' sa))).
    { unfold h'; rewrite size_set64,index_next_unsigned by exact SI; rewrite Nat2Z.inj_succ in Source; lia. }
    destruct (IH h' m' (add di (W 1)) (add si (W 1)) Arrays' Fit' Sep' Dest' Source') as [final [Copy Result]].
    exists final; split; [|exact Result].
    eapply CopyMemoryStep with (v:=v).
    + apply arrays_read_default; assumption.
    + eexists; exact (@arrays_read_default bases h m da di Arrays DB).
    + rewrite <-!wordPointer_next by assumption; exact Copy.
Qed.
Print Assumptions copy64_memory.
End AguaLCopyWordArrays.
