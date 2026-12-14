(** Composition for the existing chunks of parsed checker assembly.
    The PC of a chunk advances by the byte count of the previous rows,
    independently of directive count, instructions or labels. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Memory X64SetupStoreBytes
  X64SizedHost X64SizedImage X64ImageBlock.
Import ListNotations X64Words X64 X64Parse X64Memory X64SetupStoreBytes
  X64SizedHost X64SizedImage X64ImageBlock.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64LinkedBlocks.

Record block := Block {
  parsedChunk : certifiedChunk;
  localTargets : string -> word;
  encodings : list (list byte)
}.
Definition sourceBlock b := code (chunkFile (parsedChunk b)).
Definition sizes b := blockLayout (sourceBlock b) (encodings b).
Definition blockBytes b := List.concat (encodings b).
Fixpoint imageBytes (bs : list block) :=
  match bs with [] => [] | b::rest => blockBytes b ++ imageBytes rest end.
Fixpoint sizedProgram (bs : list block) :=
  match bs with [] => [] | b::rest => sizes b ++ sizedProgram rest end.

Inductive Checked (symbols : string -> word) : Z -> list block -> Prop :=
| checked_nil : forall start, Checked symbols start []
| checked_cons : forall start b rest,
    validBlock (localTargets b) start (sourceBlock b) (encodings b) = true ->
    TargetAgreement (localTargets b) symbols (sourceBlock b) ->
    Checked symbols (start + Z.of_nat (List.length (blockBytes b))) rest ->
    Checked symbols start (b::rest).

Lemma layout_size local start ds rows :
  validBlock local start ds rows = true ->
  totalBytes (blockLayout ds rows) = Z.of_nat (List.length (List.concat rows)).
Proof.
  revert start rows. induction ds as [|d ds IH]; intros start [|row rows] Check; try discriminate.
  - reflexivity.
  - cbn [validBlock] in Check. apply andb_true_iff in Check as [_ Next].
    change (Z.of_nat (List.length row) + totalBytes (blockLayout ds rows) =
      Z.of_nat (List.length (row ++ List.concat rows))).
    rewrite (IH _ _ Next), app_length, Nat2Z.inj_add. reflexivity.
Qed.

Theorem checked_blocks symbols image start bs :
  Checked symbols start bs ->
  BytesAt image (W start) (imageBytes bs) ->
  sizedCode (sizedProgram bs) = code (joinsFile (map parsedChunk bs)) /\
  totalBytes (sizedProgram bs) = Z.of_nat (List.length (imageBytes bs)) /\
  Forall validWidth (sizedProgram bs) /\
  DecodedRows symbols image start (sizedProgram bs).
Proof.
  intro Check. induction Check as [start|start b rest First Same Rest IH]; intro Loaded.
  - split; [reflexivity|]. split; [reflexivity|]. split; [constructor|].
    intros [|k] op n H; discriminate.
  - cbn [imageBytes] in Loaded. destruct (bytes_split _ _ _ _ Loaded) as [Here Tail].
    rewrite block_advance in Tail. destruct (IH Tail) as [Code [Length [Widths Rows]]].
    destruct (valid_block_sound _ _ _ _ _ _ First Same Here) as [Parsed [Range Decoded]].
    assert (Len : totalBytes (sizes b) = Z.of_nat (List.length (blockBytes b)))
      by exact (layout_size _ _ _ _ First).
    cbn [sizedProgram imageBytes map joinsFile appendFile code].
    split.
    + rewrite sized_code_app, Code. change (sizedCode (sizes b) = sourceBlock b) in Parsed.
      rewrite Parsed. reflexivity.
    + split.
      * rewrite total_bytes_app, Len, Length, app_length, Nat2Z.inj_add. reflexivity.
      * split.
        -- apply Forall_app. split; [exact Range|exact Widths].
        -- apply decoded_rows_app; [exact Decoded|]. now rewrite Len.
Qed.

Theorem checked_program start bs image :
  Checked (sizedLabels start (sizedProgram bs)) start bs ->
  BytesAt image (W start) (imageBytes bs) ->
  NoDup (labelNames (sizedProgram bs)) ->
  0 <= start -> start + Z.of_nat (List.length (imageBytes bs)) < wordModulus ->
  SizedLayout start (sizedProgram bs) /\
  sizedCode (sizedProgram bs) = code (joinsFile (map parsedChunk bs)) /\
  DecodedRows (sizedLabels start (sizedProgram bs)) image start (sizedProgram bs).
Proof.
  intros Check Loaded Names Low High.
  destruct (checked_blocks _ _ _ _ Check Loaded) as [Code [Length [Widths Rows]]].
  split; [constructor; [exact Widths|exact Names|exact Low|now rewrite Length]|].
  split; assumption.
Qed.

End X64LinkedBlocks.
Print Assumptions X64LinkedBlocks.checked_program.
