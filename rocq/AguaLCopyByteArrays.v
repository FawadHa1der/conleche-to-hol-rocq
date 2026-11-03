(** The fixed byte source of L.copy8w survives every word-array store.
    Separation is stated for concrete bytes, including ROM storage. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames AguaL AguaLArrayMemory
  AguaLArrayWrites AguaLBceState AguaLByteCommand AguaLCompilerRead AguaLWordArrays AguaLCopyWordArrays AguaLBulkCopyMemory.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames AguaLArrayMemory AguaLArrayWrites
  AguaLBceState AguaLByteCommand AguaLCompilerRead AguaLWordArrays AguaLCopyWordArrays AguaLBulkCopyMemory.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLCopyByteArrays.
Definition BytesWordsSeparated bases h (bs : list byte) bp := forall a i j,
  (i<List.length (AguaL.words h a))%nat -> (j<List.length bs)%nat ->
  forall k,(k<8)%nat -> offset (offset (bases a) (8*i)) k<>offset bp j.
Definition bytePointer bp i := W (U bp+U i).
Lemma bytePointer_next bp i : U i+1<wordModulus ->
  bytePointer bp (add i (W 1))=offset (bytePointer bp i) 1.
Proof. intro Fit; unfold bytePointer,offset; rewrite index_next_unsigned by exact Fit; rewrite U_W,W_add_mod; f_equal; ring. Qed.
Lemma byte_word_value b : U (W (UB b))=UB b.
Proof. rewrite U_W; apply Z.mod_small; pose proof (UB_range b); unfold wordModulus; lia. Qed.
Lemma bytes_words_set64 bases h bs bp a i v : BytesWordsSeparated bases h bs bp ->
  BytesWordsSeparated bases (AguaL.set64 h a i v) bs bp.
Proof. intros Sep b j k J K x X; rewrite size_set64 in J; exact (Sep b j k J K x X). Qed.
Lemma bytes_word_store bases h bs bp m a i v : BytesWordsSeparated bases h bs bp ->
  U i<Z.of_nat (List.length (AguaL.words h a)) -> BytesAt m bs bp ->
  BytesAt (store 8 m (wordPointer (bases a) i) (U v)) bs bp.
Proof.
  intros Sep Index Bytes j b E; rewrite store_word_frame; [apply Bytes,E|].
  intros k K Eq; rewrite wordPointer_offset in Eq.
  eapply (Sep a (Z.to_nat (U i)) j); [pose proof (U_range i); lia|eapply nth_bound,E|exact K|symmetry; exact Eq].
Qed.
Lemma bytes_read_default bs bp m i : BytesAt m bs bp -> U i<Z.of_nat (List.length bs) ->
  load 1 m (bytePointer bp i)=Some (U (W (UB (AguaL.getD (B 0) bs (U i))))).
Proof.
  intros Bytes Index; destruct (getZ_exists_bound bs (i:=U i) ltac:(pose proof (U_range i); lia)) as [b E].
  unfold AguaL.getD; rewrite E,byte_word_value; apply byte_array_read with (xs:=bs); assumption.
Qed.
Theorem copy8w_memory bases n h m da di bs bp si : WordArraysAt bases h m -> WordArraysFit h ->
  WordArraysSeparated bases h -> BytesAt m bs bp -> BytesWordsSeparated bases h bs bp ->
  Z.of_nat (List.length bs)<wordModulus ->
  U di+Z.of_nat n<=Z.of_nat (List.length (AguaL.words h da)) ->
  U si+Z.of_nat n<=Z.of_nat (List.length bs) ->
  exists final,CopyMemory Read8 1 n m (bytePointer bp si) (wordPointer (bases da) di) final /\
    WordArraysAt bases (AguaL.copy8w h da di bs si n) final /\ BytesAt final bs bp.
Proof.
  revert h m di si; induction n as [|n IH]; intros h m di si Arrays Fit Sep Bytes Apart BS Dest Source.
  - exists m; split; [constructor|split; assumption].
  - assert (DB : U di<Z.of_nat (List.length (AguaL.words h da))) by (rewrite Nat2Z.inj_succ in Dest; lia).
    assert (SB : U si<Z.of_nat (List.length bs)) by (rewrite Nat2Z.inj_succ in Source; lia).
    pose proof (@word_index_room h da di n Fit Dest) as DI.
    assert (SI : U si+1<wordModulus) by (rewrite Nat2Z.inj_succ in Source; lia).
    pose (v:=W (UB (AguaL.getD (B 0) bs (U si)))).
    pose (h':=AguaL.set64 h da di v).
    pose (m':=store 8 m (wordPointer (bases da) di) (U v)).
    assert (Arrays' : WordArraysAt bases h' m') by (apply arrays_word_store; assumption).
    assert (Fit' : WordArraysFit h') by (apply arrays_fit_set64,Fit).
    assert (Sep' : WordArraysSeparated bases h') by (apply arrays_separated_set64,Sep).
    assert (Bytes' : BytesAt m' bs bp) by (eapply bytes_word_store; eauto).
    assert (Apart' : BytesWordsSeparated bases h' bs bp) by (apply bytes_words_set64,Apart).
    assert (Dest' : U (add di (W 1))+Z.of_nat n<=Z.of_nat (List.length (AguaL.words h' da))).
    { unfold h'; rewrite size_set64,index_next_unsigned by exact DI; rewrite Nat2Z.inj_succ in Dest; lia. }
    assert (Source' : U (add si (W 1))+Z.of_nat n<=Z.of_nat (List.length bs)).
    { rewrite index_next_unsigned by exact SI; rewrite Nat2Z.inj_succ in Source; lia. }
    destruct (IH h' m' (add di (W 1)) (add si (W 1)) Arrays' Fit' Sep' Bytes' Apart' BS Dest' Source') as [final [Copy Result]].
    exists final; split; [|exact Result].
    eapply CopyMemoryStep with (v:=v).
    + apply bytes_read_default; assumption.
    + eexists; exact (@arrays_read_default bases h m da di Arrays DB).
    + rewrite <-bytePointer_next by exact SI; rewrite <-wordPointer_next by exact DI; exact Copy.
Qed.
Print Assumptions copy8w_memory.
End AguaLCopyByteArrays.
