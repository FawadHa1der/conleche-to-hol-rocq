(** The loaded text version of the generated driver's result. There is
    no external instruction map argument. Executable labels come from
    the parsed assembly with linked byte widths. Physical success gives
    acceptance by the actual pre-inlining driver, not yet a higher-level
    logical interpretation of its verdict. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse X64SetupStoreBytes
  X64CodeOverlay X64LoadedExecution X64DecodeChecker X64SizedHost X64TextImage
  X64LinkedBlocks X64LabelIndex X64IndexedSymbols X64IndexedBlocks X64RebaseImage
  AguaLAbiCall AguaLLoadedDriver AguaLDecodedDriver X64Artifact.
Import ListNotations X64Words X64 X64Parse X64SetupStoreBytes X64CodeOverlay
  X64LoadedExecution X64DecodeChecker X64SizedHost X64TextImage X64LinkedBlocks
  X64LabelIndex X64IndexedSymbols X64IndexedBlocks AguaLAbiCall
  AguaLLoadedDriver AguaLDecodedDriver.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLImageDriver.

Record LinkedChecker (start : Z) (blocks : list block) : Prop := {
  linked_chunks : map parsedChunk blocks = checkerChunks;
  linked_offsets : exists t, build (entries 0 (sizedProgram blocks)) = Some t /\
    VerifiedBlocks start t start blocks;
  linked_low : 0 <= start;
  linked_high : start + Z.of_nat (List.length (imageBytes blocks)) < wordModulus
}.

Theorem image_driver start blocks base size ip pp sp input pins target original :
  LinkedChecker start blocks ->
  BytesAt (dmem original) (W start) (imageBytes blocks) ->
  TextApart start (List.length (imageBytes blocks)) base size ip (List.length input)
    pp (List.length pins) sp ->
  AbiCall base size ip pp sp input pins target original ->
  let program := sizedProgram blocks in
  LoadedEventually (sizedLabels start program) (checkerDecode (sizedExecutable start program))
    (PhysicalReturn (textImage start (imageBytes blocks)) base size ip pp sp input pins original target)
    (State original (sizedLabels start program "ca_start"%string)).
Proof.
  intros [Chunks [t [Index Valid]] Low High] Present Apart Call.
  pose proof (text_complete start (imageBytes blocks) Low High) as Image.
  destruct (indexed_program start blocks t _ Index Valid Image Low High)
    as [Layout [Code Encoding]].
  rewrite Chunks in Code.
  exact (decoded_driver start (sizedProgram blocks) (textImage start (imageBytes blocks))
    base size ip pp sp input pins target original Layout Code Encoding
    (text_loaded _ _ _ Present) (text_apart _ _ _ _ _ _ _ _ _ Apart) Call).
Qed.

Corollary image_return_preserves_text start blocks base size ip pp sp input pins original target s :
  LinkedChecker start blocks ->
  PhysicalReturn (textImage start (imageBytes blocks)) base size ip pp sp input pins original target s ->
  BytesAt (dmem (machine s)) (W start) (imageBytes blocks).
Proof.
  intros [_ _ Low High] [Loaded _]. exact (text_retained _ _ _ Low High Loaded).
Qed.

Theorem relocated_driver start blocks bias base size ip pp sp input pins target original :
  LinkedChecker start blocks ->
  0 <= start + bias ->
  start + bias + Z.of_nat (List.length (imageBytes blocks)) < wordModulus ->
  BytesAt (dmem original) (W (start + bias)) (imageBytes blocks) ->
  TextApart (start + bias) (List.length (imageBytes blocks)) base size ip (List.length input)
    pp (List.length pins) sp ->
  AbiCall base size ip pp sp input pins target original ->
  let program := sizedProgram blocks in
  LoadedEventually (sizedLabels (start + bias) program)
    (checkerDecode (sizedExecutable (start + bias) program))
    (PhysicalReturn (textImage (start + bias) (imageBytes blocks))
      base size ip pp sp input pins original target)
    (State original (sizedLabels (start + bias) program "ca_start"%string)).
Proof.
  intros [Chunks [t [Index Valid]] Low High] ShiftLow ShiftHigh Present Apart Call.
  destruct (X64RebaseImage.rebase_image start bias blocks t Index Valid Low High ShiftLow ShiftHigh)
    as [Layout [Code Encoding]].
  rewrite Chunks in Code.
  exact (decoded_driver (start + bias) (sizedProgram blocks)
    (textImage (start + bias) (imageBytes blocks)) base size ip pp sp input pins target original
    Layout Code Encoding (text_loaded _ _ _ Present) (text_apart _ _ _ _ _ _ _ _ _ Apart) Call).
Qed.

End AguaLImageDriver.
Print Assumptions AguaLImageDriver.relocated_driver.
Print Assumptions AguaLImageDriver.image_driver.
Print Assumptions AguaLImageDriver.image_return_preserves_text.
