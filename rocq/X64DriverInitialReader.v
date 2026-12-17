(** Derive the reader equation from existing driver premises. For the
    two traversals we retain the exact numeric drive, including all
    resource stops, and identify its source continuation with the full
    inlined call on the presized heap. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64SetupStoreBytes X64TextImage
  X64DriverNanonMiss X64DriverRomBlock X64DriverRomPair X64RomPairRun
  AguaL AguaLAbiLayout AguaLCheckerImage AguaLCheckLoadedIntern AguaLCheckLoadedPresize
  AguaLRomPairSource AguaLInitialReaderAbi AguaCheckerTable AguaCheckerInlinedProgram.
Import ListNotations X64Words X64 X64SetupStoreBytes X64TextImage
  X64DriverNanonMiss X64DriverRomBlock X64DriverRomPair X64RomPairRun
  AguaLAbiLayout AguaLCheckerImage AguaLCheckLoadedIntern AguaLCheckLoadedPresize
  AguaLRomPairSource AguaLInitialReaderAbi.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64DriverInitialReader.
Local Opaque checkerTable checkerText abiFuelM presized AguaCheckerInlinedProgram.

Theorem reader_input_source b d target base size ip pp sp input pins extra :
  ReaderInputs b d target base size ip pp sp input pins extra -> InitialSource input pins.
Proof.
  intro Inputs. pose proof (reader_context Inputs) as Ctx.
  apply (initial_source input pins extra (ctx_pins _ _ _ _ _ _ _ _ _ Ctx)).
  destruct Inputs as [_ [_ [_ [Small _]]]].
  unfold halfModulus in Small. unfold wordModulus. lia.
Qed.

Lemma paired_source input pins d h :
  InitialSource input pins -> SourcePair input pins d h ->
  AguaL.run AguaCheckerInlinedProgram (Datatypes.S secondDepth)
    "intern_reserved_pins" [] (presized input pins) =
    finishReserved secondDepth (regs d RAX) h (secondWalk d h).
Proof.
  intros Source [_ [_ Continue]].
  exact (eq_trans (is_full_call _ _ Source) Continue).
Qed.

Theorem mapped_reader b d target base size ip pp sp input pins extra :
  ReaderInputs b d target base size ip pp sp input pins extra ->
  0 <= b -> 2633170 + b < wordModulus ->
  BytesAt (dmem d) (W (1500476+b)) checkerText ->
  TextApart (1500476+b) (List.length checkerText)
    base size ip (List.length input) pp (List.length pins) sp ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  InitialSource input pins /\ ThroughMiss b d G base size sp input pins (PairedTrace b G input pins).
Proof.
  intros Inputs Low High Bytes Apart G. split.
  - exact (reader_input_source b d target base size ip pp sp input pins extra Inputs).
  - exact (mapped_rom_pair b d target base size ip pp sp input pins extra Inputs Low High Bytes Apart).
Qed.

End X64DriverInitialReader.
