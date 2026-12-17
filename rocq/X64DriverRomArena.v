(** Extend the 168-tick numeric suffix through both arena checks. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64ExecutionBound X64NumericExecution
  X64CheckModeFrame X64DriverRomBlock X64DriverRomSpan X64RomNameBytes
  X64RomBlock X64RomBlockFrame X64RomSpanBytes X64RomSpanRun
  X64RomScanBytes X64RomScanRun X64DriverRomScan X64RomArenaBytes
  X64RomArenaSource X64RomArenaReads X64RomArenaSteps X64RomArenaRun
  AguaLAbiLayout AguaLPhysicalLayout AguaCheckerTable AguaCheckerInlinedData.
Import X64Words X64 X64ExecutionBound X64NumericExecution
  X64CheckModeFrame X64DriverRomBlock X64DriverRomSpan X64RomNameBytes
  X64RomBlock X64RomBlockFrame X64RomSpanBytes X64RomSpanRun
  X64RomScanBytes X64RomScanRun X64DriverRomScan X64RomArenaBytes
  X64RomArenaSource X64RomArenaReads X64RomArenaSteps X64RomArenaRun
  AguaLAbiLayout AguaLPhysicalLayout.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64DriverRomArena.
Local Opaque checkerTable AguaCheckerInlinedData0001.

Definition NumericArena b G input pins :=
  Extended G 168 19 (NumericScan b G input pins) (ArenaResult b G input pins).

Lemma arena_trace {b G input pins w r t y bits v rest} :
  RomNameFits b -> NumericArena b G input pins w r t y bits v rest ->
  drive numericExecute 187 y bits = Some (v,rest) /\ U (pc v) = b + 2437064.
Proof.
  intros Fits [Drive Boundary Result Stack]. split; [exact Drive|].
  rewrite (ar_pc _ _ _ _ _ _ Result).
  rewrite (proj2 (rom_name_addresses b Fits) 589%nat ltac:(lia)). lia.
Qed.

Lemma arena_facts b G input pins :
  SuffixFacts G 187 (NumericArena b G input pins) (ArenaResult b G input pins).
Proof. exact (extended_facts G 168 19 (NumericScan b G input pins) (ArenaResult b G input pins)). Qed.

Theorem checker_to_rom_arena b d target base size ip pp sp input pins extra :
  ReaderInputs b d target base size ip pp sp input pins extra ->
  Installed span b d base size sp -> Installed scanBlock b d base size sp ->
  Installed arenaBlock b d base size sp ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  Continues b d G base size sp input pins (NumericArena b G input pins).
Proof.
  intros Inputs SpanCode ScanCode ArenaCode G.
  exact (continue_block (k:=19%nat) (S:=ArenaResult b G input pins)
    (reader_context Inputs) ArenaCode (scan_facts b G input pins)
    (checker_to_rom_scan b d target base size ip pp sp input pins extra Inputs SpanCode ScanCode)
    (fun Write Table _ origin u => read_arena b G input pins origin u Write Table)).
Qed.

End X64DriverRomArena.
Print Assumptions
  X64RomArenaBytes.op_540
  X64RomArenaBytes.op_545
  X64RomArenaBytes.op_579
  X64RomArenaBytes.op_584
  X64RomArenaSource.generated_arena_shape
  X64RomArenaSource.generated_arena
  X64RomArenaReads.cursor_read
  X64RomArenaReads.length_read
  X64RomArenaSteps.get_tier
  X64RomArenaSteps.get_index
  X64RomArenaSteps.get_length
  X64RomArenaSteps.check_offset
  X64RomArenaRun.read_arena
  X64DriverRomArena.arena_trace
  X64DriverRomArena.checker_to_rom_arena.
