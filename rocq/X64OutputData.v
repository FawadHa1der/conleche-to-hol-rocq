(** Exact C string and signed reason-table loads from the two retained
    ranges of the ELF. All addresses are relative to the image bias. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64SetupStoreBytes
  X64ELFMapping X64OutputSteps X64OutputFrame X64OutputExecution
  X64OutputTable X64OutputLiterals AguaLCheckerVerdictData.
Import ListNotations X64Words X64 X64Memory X64SetupStoreBytes X64ELFMapping
  X64OutputSteps X64OutputFrame X64OutputExecution X64OutputTable X64OutputLiterals.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64OutputData.

Definition terminated (xs : list Z) := map B xs ++ [B 0].
Definition validChars := forallb (fun n : Z => (1 <=? n) && (n <? 256)).
Definition CString m p xs :=
  validChars xs = true /\ BytesAt m p (terminated xs).

Definition delta row := position row - 1454308.
Definition dispBytes row := map (fun i => byteAt i (delta row)) (seq 0 4).

(** This predicate specifies only bytes in the file, before any load or
    instruction. Row zero points to the empty message. *)
Record DataFile (f : file) : Prop := MkDataFile {
  fmtAccept : FileAt f 10639 (terminated acceptText);
  fmtExhaust : FileAt f 11070 (terminated exhaustText);
  fmtOK : FileAt f 4713 (terminated okText);
  fmtReject : FileAt f 4051 (terminated rejectText);
  fmtDecline : FileAt f 10259 (terminated declineText);
  fmtError : FileAt f 4241 (terminated errorText);
  fmtEmpty : FileAt f 4286 (terminated emptyText);
  fmtColon : FileAt f 11080 (terminated colonText);
  reasonData : forall i row, nth_error rows i = Some row ->
    FileAt f (1454308 + 4 * Z.of_nat i) (dispBytes row) /\
    FileAt f (position row) (terminated (message row))
}.

Definition fits row :=
  (0 <=? position row) &&
  (position row + Z.of_nat (List.length (terminated (message row))) <=? 12400) &&
  validChars (message row).

Lemma class_table : map classTag rows = reasonTags.
Proof. vm_compute. reflexivity. Qed.
Lemma all_fit : forallb fits rows = true.
Proof. vm_compute. reflexivity. Qed.
Lemma size : List.length rows = 160%nat.
Proof. reflexivity. Qed.

Local Opaque rows reasonTags.
Lemma find i cls :
  nth_error reasonTags i = Some cls ->
  exists row, nth_error rows i = Some row /\ classTag row = cls.
Proof.
  rewrite <- class_table, nth_error_map.
  destruct (nth_error rows i) as [row|] eqn:At; [|discriminate].
  cbn [option_map]. intro Hit. injection Hit as Tag.
  exists row. split; [reflexivity|exact Tag].
Qed.

Lemma in_range i row :
  nth_error rows i = Some row ->
  (i < 160)%nat /\ 0 <= position row /\
  position row + Z.of_nat (List.length (terminated (message row))) <= 12400 /\
  validChars (message row) = true.
Proof.
  intro At. split.
  - rewrite <- size. apply nth_error_Some. rewrite At. discriminate.
  - pose proof all_fit as Good. apply forallb_forall with (x:=row) in Good;
      [|exact (nth_error_In _ _ At)].
    unfold fits in Good. rewrite !andb_true_iff, !Z.leb_le in Good. tauto.
Qed.

Lemma string_read f b m a xs :
  ImageAt f b m -> FileAt f a (terminated xs) ->
  0 <= a -> a + Z.of_nat (List.length (terminated xs)) <= 12400 ->
  validChars xs = true -> CString m (site b a) xs.
Proof.
  intros Image Bytes Lo Hi Chars. split; [exact Chars|].
  refine (to_bytes f b m a a _ Image Bytes _). intros i Bound. unfold Offsets. lia.
Qed.

Lemma displacement j row :
  (j < 4)%nat -> nth_error (dispBytes row) j = Some (byteAt j (delta row)).
Proof.
  intro Bound. destruct j as [|[|[|[|j]]]]; try reflexivity; lia.
Qed.

Lemma signed_value row :
  0 <= position row <= 12400 ->
  1454308 + sign32 (delta row mod bytesModulus 4) = position row.
Proof.
  intro Range. change (1454308 + sign32 (delta row mod 4294967296) = position row).
  assert (Modulo : delta row mod 4294967296 = delta row + 4294967296).
  { symmetry. apply Z.mod_unique with (q := -1); unfold delta; [left;lia|lia]. }
  rewrite Modulo. unfold sign32,delta.
  destruct (position row - 1454308 + 4294967296 <? 2147483648) eqn:Test.
  - apply Z.ltb_lt in Test. lia.
  - lia.
Qed.

Local Opaque site.
Theorem read_reason f b branch out i row raw :
  DataFile f -> ImageAt f b branch -> ImageAt f b out ->
  nth_error rows i = Some row ->
  load 4 branch (tableEntry b (Z.of_nat i)) = Some raw ->
  1454308 + sign32 raw = position row /\
  CString out (site b (1454308 + sign32 raw)) (message row).
Proof.
  intros File Before After At Read.
  destruct (in_range _ _ At) as (Index & Lo & Hi & Chars).
  destruct (reasonData f File i row At) as [Displacement Text].
  assert (Loaded : load 4 branch (tableEntry b (Z.of_nat i)) =
      Some (delta row mod bytesModulus 4)).
  { apply load_cells. intros j Bound. unfold tableEntry.
    rewrite (advance b (1454308+4*Z.of_nat i) j _ eq_refl).
    rewrite (Before (1454308+4*Z.of_nat i+Z.of_nat j) (1454308+4*Z.of_nat i+Z.of_nat j)) by (unfold Offsets;lia).
    rewrite (proj2 (proj2 Displacement) _ _ (displacement j row Bound)). reflexivity. }
  rewrite Read in Loaded. injection Loaded as Value.
  assert (Pointer : 1454308 + sign32 raw = position row).
  { rewrite Value. apply signed_value. lia. }
  split; [exact Pointer|]. rewrite Pointer.
  exact (string_read _ _ _ _ _ After Text Lo Hi Chars).
Qed.

End X64OutputData.
Print Assumptions X64OutputData.class_table X64OutputData.all_fit X64OutputData.read_reason.
