(** Add the first two character visits to the same 150-tick suffix.
    Each extension can use [Continues] directly as the previous proof,
    retaining all quantified states and the original driver witnesses. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64ExecutionBound X64NumericExecution
  X64CheckModeFrame X64DriverRomBlock X64DriverRomSpan X64RomNameBytes
  X64RomBlock X64RomBlockFrame X64RomSpanBytes X64RomSpanRun
  X64RomScanBytes X64RomScanSource X64RomScanReads X64RomScanSteps X64RomScanRun
  AguaLAbiLayout AguaLPhysicalLayout AguaCheckerTable AguaCheckerInlinedData.
Import X64Words X64 X64ExecutionBound X64NumericExecution
  X64CheckModeFrame X64DriverRomBlock X64DriverRomSpan X64RomNameBytes
  X64RomBlock X64RomBlockFrame X64RomSpanBytes X64RomSpanRun
  X64RomScanBytes X64RomScanSource X64RomScanReads X64RomScanSteps X64RomScanRun
  AguaLAbiLayout AguaLPhysicalLayout.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64DriverRomScan.
Local Opaque checkerTable AguaCheckerInlinedData0001.

Definition Continues b d G base size sp input pins (P : Suffix) :=
  forall Q : state -> Prop,
  (forall w r t y bits v rest, P w r t y bits v rest ->
    (forall q, CodeOutside base size sp q -> dmem (machine v) q = dmem d q) -> Q v) ->
  ThroughBlock b d G base size sp input pins P Q.

Lemma continue_block {b d G base size sp input pins extra c n k P R S} :
  ReaderContext b d G base size sp input pins extra ->
  Installed c b d base size sp -> SuffixFacts G n P R ->
  Continues b d G base size sp input pins P ->
  (FrameAccess c b G -> layoutTable G = checkerTable -> pins = AguaCheckerInlinedData0001 ++ extra ->
    Executes c b G R S k) ->
  Continues b d G base size sp input pins (Extended G n k P S).
Proof.
  intros Ctx Code Facts Prior Run.
  exact (append_block Ctx Code Facts (Prior (fun _ => True) (fun _ _ _ _ _ _ _ _ _ => I)) Run).
Qed.

Definition NumericScan b G input pins :=
  Extended G 150 18 (NumericSpan b G input pins) (ScanResult b G input pins).

Lemma scan_trace {b G input pins w r t y bits v rest} :
  RomNameFits b -> NumericScan b G input pins w r t y bits v rest ->
  drive numericExecute 168 y bits = Some (v,rest) /\ U (pc v) = b + 2436945.
Proof.
  intros Fits [Drive Boundary Result Stack]. split; [exact Drive|].
  rewrite (sc_pc _ _ _ _ _ _ Result).
  rewrite (proj2 (rom_name_addresses b Fits) 470%nat ltac:(lia)). lia.
Qed.

Lemma scan_facts b G input pins :
  SuffixFacts G 168 (NumericScan b G input pins) (ScanResult b G input pins).
Proof. exact (extended_facts G 150 18 (NumericSpan b G input pins) (ScanResult b G input pins)). Qed.

Theorem checker_to_rom_scan b d target base size ip pp sp input pins extra :
  ReaderInputs b d target base size ip pp sp input pins extra ->
  Installed span b d base size sp -> Installed scanBlock b d base size sp ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  Continues b d G base size sp input pins (NumericScan b G input pins).
Proof.
  intros Inputs SpanCode ScanCode G.
  exact (continue_block (k:=18%nat) (S:=ScanResult b G input pins)
    (reader_context Inputs) ScanCode (span_facts b G input pins)
    (checker_to_rom_span b d target base size ip pp sp input pins extra Inputs SpanCode)
    (fun Write Table Match origin u => read_scan b G input pins extra origin u Write Table Match)).
Qed.

End X64DriverRomScan.
Print Assumptions
  X64RomScanBytes.op_460
  X64RomScanBytes.op_465
  X64RomScanSource.generated_scan_shape
  X64RomScanSource.generated_scan
  X64RomScanReads.class_slice
  X64RomScanReads.char_reads
  X64RomScanSteps.one_char
  X64RomScanSteps.two_chars
  X64RomScanSteps.scan_spill
  X64RomScanRun.read_scan
  X64DriverRomScan.scan_trace
  X64DriverRomScan.checker_to_rom_scan.
