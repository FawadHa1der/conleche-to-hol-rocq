(** Discharge installation from the actual checker text and ABI separation.
    The bytes start 40 bytes into chunk 362 plus 279 bytes into rom_name.
    The segment ends immediately before the Copy8W loop. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64SetupStoreBytes
  X64CheckModeBytes X64CheckModeFrame X64AbiOverlay X64TextImage
  X64LinkedBlocks X64CheckerGroup036 X64RomMappedChunk X64RomNameBytes
  X64RomBlock X64DriverRomBlock X64DriverRomScan X64DriverRomCopyPrep
  AguaLCheckerImage AguaLAbiLayout AguaLPhysicalLayout AguaCheckerTable.
Import X64Words X64 X64Memory X64SetupStoreBytes X64CheckModeBytes X64CheckModeFrame
  X64AbiOverlay X64TextImage X64LinkedBlocks X64RomMappedChunk X64RomNameBytes
  X64RomBlock X64DriverRomBlock X64DriverRomScan X64DriverRomCopyPrep
  AguaLCheckerImage AguaLAbiLayout AguaLPhysicalLayout.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64RomMappedPrep.

Local Opaque checkerText.

Lemma chunk_piece :
  firstn 428 (skipn 319 (blockBytes X64CheckerBytes0362.linkedBlock)) =
    map B (octets prepSegment).
Proof.
  change (firstn 428 (skipn 319 (List.concat X64CheckerBytes0362.rows)) =
    map B (octets prepSegment)).
  vm_compute. reflexivity.
Qed.

Lemma chunk_address b :
  offset (W (2436435+b)) 319 = romNameOffset b (firstPC prepSegment).
Proof.
  rewrite (proj1 prep_extent), rom_name_address. unfold offset.
  rewrite U_W, W_add_mod. f_equal.
  change (2436435 + b + 319 = b + 2436475 + 279). lia.
Qed.

Lemma prep_image b m :
  BytesAt m (W (1500476+b)) checkerText -> BlockImage prepSegment b m.
Proof.
  intro Loaded.
  pose proof (subpiece_loaded _ _ _ 319 428 (chunk_loaded b m Loaded)) as Piece.
  rewrite chunk_address, chunk_piece in Piece. exact Piece.
Qed.

Lemma block_in_text c b base size ip ni pp np sp :
  RomNameFits b ->
  (firstPC c + List.length (octets c) <= 949)%nat ->
  TextApart (1500476+b) (List.length checkerText) base size ip ni pp np sp ->
  BlockPlacement c b base size sp.
Proof.
  intros Fits Limit Apart i Range x Touch Same.
  specialize (Apart x (or_introl Touch)).
  unfold inside in Range.
  rewrite checker_extent, <- Same, (proj2 (rom_name_addresses b Fits) i ltac:(lia)) in Apart.
  lia.
Qed.

Lemma prep_installed b d base size ip ni pp np sp :
  0 <= b -> 2633170 + b < wordModulus ->
  BytesAt (dmem d) (W (1500476+b)) checkerText ->
  TextApart (1500476+b) (List.length checkerText) base size ip ni pp np sp ->
  Installed prepSegment b d base size sp.
Proof.
  intros Low High Loaded Apart. split.
  - exact (prep_image b _ Loaded).
  - refine (block_in_text prepSegment b base size ip ni pp np sp _ _ Apart).
    + unfold RomNameFits. lia.
    + rewrite (proj1 prep_extent), (proj2 prep_extent). lia.
Qed.

Theorem mapped_copy_prep b d target base size ip pp sp input pins extra :
  ReaderInputs b d target base size ip pp sp input pins extra ->
  0 <= b -> 2633170 + b < wordModulus ->
  BytesAt (dmem d) (W (1500476+b)) checkerText ->
  TextApart (1500476+b) (List.length checkerText)
    base size ip (List.length input) pp (List.length pins) sp ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  Continues b d G base size sp input pins (NumericPrep b G input pins).
Proof.
  intros Inputs Low High Loaded Apart.
  exact (checker_to_copy_prep b d target base size ip pp sp input pins extra Inputs
    (prep_installed b d base size ip _ pp _ sp Low High Loaded Apart)).
Qed.

End X64RomMappedPrep.
Print Assumptions X64RomMappedPrep.chunk_piece X64RomMappedPrep.prep_installed
  X64RomMappedPrep.mapped_copy_prep.
