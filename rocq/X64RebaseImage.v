(** Relocate the complete image without computing another 453 families
    of instruction witnesses. The symbol table contains offsets relative
    to the text, so only the instruction address and each direct transfer
    destination change. Bounds apply to the entire relocated interval. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64SizedHost X64SizedImage
  X64LinkedBlocks X64LabelIndex X64IndexedSymbols X64IndexedBlocks
  X64DecodeRebase X64RebaseSymbols X64TextImage X64TextRebase.
Import X64Words X64 X64Parse X64SizedHost X64SizedImage X64LinkedBlocks
  X64LabelIndex X64IndexedSymbols X64IndexedBlocks X64DecodeRebase
  X64RebaseSymbols X64TextImage X64TextRebase.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64RebaseImage.

Lemma rebase_rows start bias bs t :
  build (entries 0 (sizedProgram bs)) = Some t ->
  VerifiedBlocks start t start bs ->
  0 <= start + bias ->
  start + bias + Z.of_nat (List.length (imageBytes bs)) < wordModulus ->
  DecodedRows (sizedLabels start (sizedProgram bs))
    (textImage start (imageBytes bs)) start (sizedProgram bs) ->
  DecodedRows (sizedLabels (start + bias) (sizedProgram bs))
    (textImage (start + bias) (imageBytes bs)) (start + bias) (sizedProgram bs).
Proof.
  intros Index Blocks Lo Hi Rows k op n At.
  destruct (Rows k op n At) as [row [Len [Bytes Decode]]].
  exists row. split; [exact Len|].
  unfold sizedPC in *.
  replace (start + bias + sizeBefore (sizedProgram bs) k)
    with (start + sizeBefore (sizedProgram bs) k + bias) by lia.
  split.
  - exact (text_rebase start bias _ _ _ Lo Hi Bytes).
  - refine (decode_rebase _ _ _ _ bias _ _ _ Decode _).
    intro Transfer.
    destruct (resolved_branches _ _ _ _ _ Index Blocks k op n At Transfer)
      as [z Found].
    exact (shifted_target start _ t _ bias z Index Found).
Qed.

Theorem rebase_image start bias bs t :
  build (entries 0 (sizedProgram bs)) = Some t ->
  VerifiedBlocks start t start bs ->
  0 <= start -> start + Z.of_nat (List.length (imageBytes bs)) < wordModulus ->
  0 <= start + bias ->
  start + bias + Z.of_nat (List.length (imageBytes bs)) < wordModulus ->
  SizedLayout (start + bias) (sizedProgram bs) /\
  sizedCode (sizedProgram bs) = code (joinsFile (map parsedChunk bs)) /\
  DecodedRows (sizedLabels (start + bias) (sizedProgram bs))
    (textImage (start + bias) (imageBytes bs)) (start + bias) (sizedProgram bs).
Proof.
  intros Index Blocks Lo Hi ShiftLow ShiftHigh.
  pose proof (text_complete start (imageBytes bs) Lo Hi) as Loaded.
  destruct (checked_blocks _ _ _ _ (indexed_blocks _ _ _ _ _ Index Blocks) Loaded)
    as [Code [Length [Widths Rows]]].
  split.
  - constructor; [exact Widths|exact (proj1 (index_agrees _ _ Index))|exact ShiftLow|].
    now rewrite Length.
  - split; [exact Code|].
    exact (rebase_rows _ _ _ _ Index Blocks ShiftLow ShiftHigh Rows).
Qed.

Lemma rebase_label start xs name dest bias :
  sizedLabels start xs name = W dest -> W dest <> W (-1) ->
  sizedLabels (start + bias) xs name = W (dest + bias).
Proof.
  unfold sizedLabels. destruct (labelOffset xs name) as [off|].
  - intros Same _. replace (start + bias + off) with (start + off + bias) by lia.
    rewrite <- (W_add_mod (start + off) bias), <- U_W, Same, U_W, W_add_mod.
    reflexivity.
  - congruence.
Qed.

End X64RebaseImage.
Print Assumptions X64RebaseImage.rebase_label.
Print Assumptions X64RebaseImage.rebase_image.
