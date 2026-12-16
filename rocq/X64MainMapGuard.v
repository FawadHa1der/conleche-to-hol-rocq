(** Decode the ten scalar instructions from the first successful fstat
    to the file mapping decision. Both fields are read from current
    memory, including st_size when the mode is not a regular file. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64Proofs X64SetupStoreBytes
  X64ExecutionBound X64MainMoves X64PrintGuard X64ELFMapping X64OutputExecution
  X64OutputSteps X64OutputFrame X64CallerSelect X64MainMapDecode X64MainMapFlags.
Import ListNotations X64Words X64 X64Memory X64Proofs X64SetupStoreBytes X64ExecutionBound
  X64MainMoves X64PrintGuard X64ELFMapping X64OutputExecution X64OutputSteps
  X64OutputFrame X64CallerSelect X64MainMapDecode X64MainMapFlags.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64MainMapGuard.

Definition fileMask := [B 184; B 0; B 240; B 0; B 0].
Definition loadMode := [B 35; B 68; B 36; B 64].
Definition cmpFile := [B 61; B 0; B 128; B 0; B 0].
Definition saveRegular := [B 15; B 148; B 192].
Definition loadSize := [B 76; B 139; B 116; B 36; B 88].
Definition testSize := [B 77; B 133; B 246].
Definition savePositive := [B 15; B 159; B 193].
Definition combineBits := [B 32; B 193].
Definition requireOne := [B 128; B 249; B 1].
Definition toFallback := [B 117; B 54].
Definition noAddress := [B 49; B 255].
Definition lengthArg := [B 76; B 137; B 246].
Definition protRead := [B 186; B 1; B 0; B 0; B 0].
Definition mapPrivate := [B 185; B 2; B 0; B 0; B 0].
Definition mapFd := [B 65; B 137; B 232].
Definition noOffset := [B 69; B 49; B 201].
Definition mapDisp := [B 26; B 81; B 17; B 0].
Definition mapText := fileMask ++ loadMode ++ cmpFile ++ saveRegular ++ loadSize ++
  testSize ++ savePositive ++ combineBits ++ requireOne ++ toFallback ++ noAddress ++
  lengthArg ++ protRead ++ mapPrivate ++ mapFd ++ noOffset ++ (B 232 :: mapDisp).
Definition MapAt m b := BytesAt m (site b 1498409) mapText.

Lemma map_size : Z.of_nat (List.length mapText) = 61.
Proof. reflexivity. Qed.

Lemma map_loaded f b m :
  ImageAt f b m -> FileAt f 1494313 mapText -> MapAt m b.
Proof.
  intros Image Code. refine (to_bytes f b m 1498409 1494313 mapText Image Code _).
  intros i Bound. pose proof map_size. unfold Offsets. lia.
Qed.

Definition ModeAt d mode := load 4 (dmem d) (offset (regs d RSP) 64) = Some mode.
Definition rest3 bits := skip (skip (skip bits)).
Definition guardData d mode size (bits : Bits) :=
  decision (marked d mode size (bits 0%nat) (bits 1%nat)) (bits 2%nat).

Local Opaque W U load mapExecute.

Lemma mask_step b d bits mode :
  ModeAt d mode -> BytesAt (dmem d) (site b 1498414) loadMode ->
  Tick b 1498414 d bits 1498418 (andMemory d RAX (W mode) (bits 0%nat)) (skip bits).
Proof.
  intros Read Code. refine (scalar_step b 1498414 1498418 d bits loadMode
    (AndMem32 RAX (Addr RSP None 64)) 4 _ _ _ eq_refl _ _ _ Code).
  - cbn [loadMode List.length]. lia.
  - intro. unfold Fresh. repeat split; reflexivity.
  - intro. reflexivity.
  - cbn [runScalar]. unfold readMem.
    assert (At : addr d (Addr RSP None 64) = offset (regs d RSP) 64).
    { unfold addr, offset. cbn [base displacement index]. now rewrite Z.add_0_r. }
    unfold ModeAt in Read. rewrite At, Read. reflexivity.
Qed.

Lemma mode_run b d bits mode :
  MapAt (dmem d) b -> ModeAt d mode ->
  drive mapExecute 4 (State d (site b 1498409)) bits =
    Some (State (modeResult d mode (bits 0%nat)) (site b 1498426),skip bits).
Proof.
  intros Code Read.
  pose proof (extra_step b 1498409 1498414 d bits fileMask (Imm32 RAX 61440) 5
    (maskReady d) bits ltac:(cbn [fileMask List.length]; lia) eq_refl
    ltac:(intro; reflexivity) ltac:(intro; reflexivity) eq_refl
    (subbytes _ b 1498409 mapText 0 fileMask eq_refl Code)) as Init.
  pose proof (mask_step b (maskReady d) bits mode Read
    (subbytes _ b 1498409 mapText 5 loadMode eq_refl Code)) as Mask.
  pose proof (scalar_step b 1498418 1498423 (modeMasked d mode (bits 0%nat)) (skip bits)
    cmpFile (CmpAcc 32768) 5 (modeChecked d mode (bits 0%nat)) (skip bits)
    ltac:(cbn [cmpFile List.length]; lia) eq_refl
    ltac:(intro; unfold Fresh; repeat split; reflexivity) ltac:(intro; reflexivity) eq_refl
    (subbytes _ b 1498409 mapText 9 cmpFile eq_refl Code)) as Cmp.
  pose proof (scalar_step b 1498423 1498426 (modeChecked d mode (bits 0%nat)) (skip bits)
    saveRegular (SetByte CE RAX) 3 (modeResult d mode (bits 0%nat)) (skip bits)
    ltac:(cbn [saveRegular List.length]; lia) eq_refl
    ltac:(intro; unfold Fresh; repeat split; reflexivity) ltac:(intro; reflexivity) eq_refl
    (subbytes _ b 1498409 mapText 14 saveRegular eq_refl Code)) as Save.
  refine (chain _ _ _ _ _ _ _ 3 _ _ (ordinary _ _ _ _ _ _ _ Init) _).
  refine (chain _ _ _ _ _ _ _ 2 _ _ Mask _).
  refine (chain _ _ _ _ _ _ _ 1 _ _ Cmp _).
  exact (chain _ _ _ _ _ _ _ 0 _ _ Save eq_refl).
Qed.

Lemma size_run b d bits size :
  MapAt (dmem d) b -> Slot d 88 size ->
  drive mapExecute 3 (State d (site b 1498426)) bits =
    Some (State (sizeResult (setReg d R14 size) (bits 0%nat)) (site b 1498437),skip bits).
Proof.
  intros Code Read.
  set (s := setReg d R14 size).
  pose proof (load_slot b 1498426 1498431 d bits loadSize 5 R14 88 size
    ltac:(cbn [loadSize List.length]; lia) eq_refl ltac:(intro; reflexivity) Read
    (subbytes _ b 1498409 mapText 17 loadSize eq_refl Code)) as LoadSize.
  pose proof (scalar_step b 1498431 1498434 s bits testSize (ScalarExtra (TestSelf R14)) 3
    (sizeFlags s (bits 0%nat)) (skip bits) ltac:(cbn [testSize List.length]; lia) eq_refl
    ltac:(intro; unfold Fresh; repeat split; reflexivity) ltac:(intro; reflexivity) eq_refl
    (subbytes _ b 1498409 mapText 22 testSize eq_refl Code)) as Test.
  pose proof (scalar_step b 1498434 1498437 (sizeFlags s (bits 0%nat)) (skip bits)
    savePositive (SetByte CG RCX) 3 (sizeResult s (bits 0%nat)) (skip bits)
    ltac:(cbn [savePositive List.length]; lia) eq_refl
    ltac:(intro; unfold Fresh; repeat split; reflexivity) ltac:(intro; reflexivity) eq_refl
    (subbytes _ b 1498409 mapText 25 savePositive eq_refl Code)) as Save.
  refine (chain _ _ _ _ _ _ _ 2 _ _ (ordinary _ _ _ _ _ _ _ LoadSize) _).
  refine (chain _ _ _ _ _ _ _ 1 _ _ Test _).
  exact (chain _ _ _ _ _ _ _ 0 _ _ Save eq_refl).
Qed.

Lemma jump_step b d bits :
  BytesAt (dmem d) (site b 1498442) toFallback ->
  Step b 1498442 d bits (if test CNE (status d) then 1498498 else 1498444) d bits.
Proof.
  intro Code. refine (conditional b 1498442 1498444 1498498 54 d bits toFallback CNE
    _ eq_refl eq_refl _ _ Code).
  - cbn [toFallback List.length]. lia.
  - intro. reflexivity.
  - intro suffix. set (p := site b 1498442).
    change ((if X64Words.eqb (add (offset p 2) (W 54)) (add (offset p 2) (W 54))
      then Some (JumpIf CNE EmptyString,2%nat) else None) =
      Some (JumpIf CNE EmptyString,2%nat)).
    now rewrite X64Words.eqb_refl.
Qed.

Lemma select_run b d bits :
  MapAt (dmem d) b ->
  let out := decision d (bits 0%nat) in
  drive mapExecute 3 (State d (site b 1498437)) bits =
    Some (State out (site b (if test CNE (status out) then 1498498 else 1498444)),skip bits).
Proof.
  intros Code out.
  pose proof (scalar_step b 1498437 1498439 d bits combineBits (AndByte RCX RAX) 2
    (combined d (bits 0%nat)) (skip bits) ltac:(cbn [combineBits List.length]; lia)
    eq_refl ltac:(intro; unfold Fresh; repeat split; reflexivity)
    ltac:(intro; reflexivity) eq_refl
    (subbytes _ b 1498409 mapText 28 combineBits eq_refl Code)) as Join.
  pose proof (scalar_step b 1498439 1498442 (combined d (bits 0%nat)) (skip bits)
    requireOne (CmpByte RCX 1) 3 out (skip bits)
    ltac:(cbn [requireOne List.length]; lia) eq_refl
    ltac:(intro; unfold Fresh; repeat split; reflexivity) ltac:(intro; reflexivity) eq_refl
    (subbytes _ b 1498409 mapText 30 requireOne eq_refl Code)) as Cmp.
  pose proof (jump_step b out (skip bits)
    (subbytes _ b 1498409 mapText 33 toFallback eq_refl Code)) as Jump.
  refine (chain _ _ _ _ _ _ _ 2 _ _ Join _).
  refine (chain _ _ _ _ _ _ _ 1 _ _ Cmp _).
  exact (chain _ _ _ _ _ _ _ 0 _ _ (ordinary _ _ _ _ _ _ _ Jump) eq_refl).
Qed.

Theorem guard b d bits mode size :
  MapAt (dmem d) b -> ModeAt d mode -> Slot d 88 size ->
  drive mapExecute 10 (State d (site b 1498409)) bits =
    Some (State (guardData d mode size bits)
      (site b (if negb (eligible mode size) then 1498498 else 1498444)),rest3 bits).
Proof.
  intros Code Read Length.
  assert (Range : 0 <= mode < 4294967296)
    by exact (@load_range 4 (dmem d) (offset (regs d RSP) 64) mode Read).
  pose proof (mode_run b d bits mode Code Read) as A.
  pose proof (size_run b (modeResult d mode (bits 0%nat)) (skip bits) size Code Length) as B1.
  pose proof (select_run b (marked d mode size (bits 0%nat) (bits 1%nat))
    (skip (skip bits)) Code) as C.
  cbn zeta in C. rewrite (classified d mode size _ _ _ Range) in C.
  exact (X64MainMoves.drive_more mapExecute 4 6 _ _ _ _ _ _ A
    (X64MainMoves.drive_more mapExecute 3 3 _ _ _ _ _ _ B1 C)).
Qed.

End X64MainMapGuard.
Print Assumptions X64MainMapGuard.guard.
