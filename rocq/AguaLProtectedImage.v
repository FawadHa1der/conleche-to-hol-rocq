(** Protect caller bytes or data across the entire decoded program.
    A separate image may occupy addresses outside the ABI footprint.
    It need not be adjacent to the index of checker instructions. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64CodeOverlay X64AbiOverlay X64SetupStoreBytes
  X64LoadedExecution X64DecodeChecker X64SizedImage X64SizedHost X64LinkedBlocks
  X64RebaseImage X64TextImage AguaLAbiCall AguaLImageDriver AguaLLoadedDriver
  AguaLDecodedDriver.
Import X64Words X64 X64CodeOverlay X64AbiOverlay X64SetupStoreBytes X64LoadedExecution
  X64DecodeChecker X64SizedImage X64SizedHost X64LinkedBlocks X64TextImage
  AguaLAbiCall AguaLImageDriver AguaLLoadedDriver AguaLDecodedDriver.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLProtectedImage.

Definition overlay (primary extra : memory) (q : word) :=
  match primary q with Some b => Some b | None => extra q end.

Lemma loaded primary extra m :
  LoadedImage primary m -> LoadedImage extra m -> LoadedImage (overlay primary extra) m.
Proof.
  intros First Second q b. unfold overlay.
  destruct (primary q) as [x|] eqn:At; [|exact (Second q b)].
  intro Same. injection Same as Eq. subst x. exact (First q b At).
Qed.

Lemma split_loaded primary extra original final :
  LoadedImage primary original -> LoadedImage extra original ->
  LoadedImage (overlay primary extra) final ->
  LoadedImage primary final /\ LoadedImage extra final.
Proof.
  intros First Second Both. split.
  - intros q b At. apply Both. unfold overlay. now rewrite At.
  - intros q b At. apply Both. unfold overlay.
    destruct (primary q) as [x|] eqn:Hit; [|exact At].
    exact (eq_trans (eq_sym (First _ _ Hit)) (Second _ _ At)).
Qed.

Lemma apart primary extra base size ip ni pp np sp :
  AbiImageApart primary base size ip ni pp np sp ->
  AbiImageApart extra base size ip ni pp np sp ->
  AbiImageApart (overlay primary extra) base size ip ni pp np sp.
Proof. intros First Second x At. unfold overlay. rewrite (First x At). exact (Second x At). Qed.

Lemma decoded symbols primary extra start xs :
  DecodedRows symbols primary start xs ->
  DecodedRows symbols (overlay primary extra) start xs.
Proof.
  intros Rows k op n At.
  destruct (Rows _ _ _ At) as (row & Len & Read & Decode).
  exists row. split; [exact Len|]. split; [|exact Decode].
  intros i b Cell. unfold overlay. now rewrite (Read _ _ Cell).
Qed.

Theorem protected_driver start blocks bias base size ip pp sp input pins target original extra :
  LinkedChecker start blocks ->
  0 <= start + bias ->
  start + bias + Z.of_nat (List.length (imageBytes blocks)) < wordModulus ->
  BytesAt (dmem original) (W (start + bias)) (imageBytes blocks) ->
  TextApart (start + bias) (List.length (imageBytes blocks)) base size ip (List.length input)
    pp (List.length pins) sp ->
  LoadedImage extra (dmem original) ->
  AbiImageApart extra base size ip (List.length input) pp (List.length pins) sp ->
  AbiCall base size ip pp sp input pins target original ->
  let program := sizedProgram blocks in
  LoadedEventually (sizedLabels (start + bias) program)
    (checkerDecode (sizedExecutable (start + bias) program))
    (PhysicalReturn (overlay (textImage (start + bias) (imageBytes blocks)) extra)
      base size ip pp sp input pins original target)
    (State original (sizedLabels (start + bias) program "ca_start"%string)).
Proof.
  intros [Chunks [t [Index Valid]] Low High] ShiftLow ShiftHigh Present Text Stored Frame Call.
  destruct (X64RebaseImage.rebase_image start bias blocks t Index Valid Low High ShiftLow ShiftHigh)
    as [Layout [Code Encoding]].
  rewrite Chunks in Code.
  exact (decoded_driver (start + bias) (sizedProgram blocks)
    (overlay (textImage (start + bias) (imageBytes blocks)) extra)
    base size ip pp sp input pins target original Layout Code
    (decoded _ _ _ _ _ Encoding) (loaded _ _ _ (text_loaded _ _ _ Present) Stored)
    (apart _ _ _ _ _ _ _ _ _ (text_apart _ _ _ _ _ _ _ _ _ Text) Frame) Call).
Qed.

End AguaLProtectedImage.
Print Assumptions AguaLProtectedImage.protected_driver.
