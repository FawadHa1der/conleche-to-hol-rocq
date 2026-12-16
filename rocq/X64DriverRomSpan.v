(** The additional premise is the image and placement of the interval
    preparation block. The exact 124-tick prefix, its bitstream and
    witnesses remain available through ext_boundary. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64ExecutionBound X64NumericExecution
  X64CheckModeFrame X64DriverRomWord X64DriverRomBlock X64RomNameBytes X64RomWordSteps
  X64RomBlock X64RomBlockFrame X64RomSpanBytes X64RomSpanSteps X64RomSpanRun
  AguaLAbiLayout AguaLPhysicalLayout AguaCheckerTable.
Import X64Words X64 X64ExecutionBound X64NumericExecution
  X64CheckModeFrame X64DriverRomWord X64DriverRomBlock X64RomNameBytes X64RomWordSteps
  X64RomBlock X64RomBlockFrame X64RomSpanBytes X64RomSpanSteps X64RomSpanRun
  AguaLAbiLayout AguaLPhysicalLayout.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64DriverRomSpan.
Local Opaque checkerTable.

Definition NumericSpan b G input pins :=
  Extended G 124 26 (AtWord b G input pins) (SpanResult b G input pins).

Lemma span_trace {b G input pins w r t y bits v rest} :
  RomNameFits b -> NumericSpan b G input pins w r t y bits v rest ->
  drive numericExecute 150 y bits = Some (v,rest) /\ U (pc v) = b + 2436887.
Proof.
  intros Fits [Drive Boundary Result Stack]. exact (conj Drive (span_address Fits Result)).
Qed.

Lemma span_facts b G input pins :
  SuffixFacts G 150 (NumericSpan b G input pins) (SpanResult b G input pins).
Proof. exact (extended_facts G 124 26 (AtWord b G input pins) (SpanResult b G input pins)). Qed.

Theorem checker_to_rom_span b d target base size ip pp sp input pins extra :
  ReaderInputs b d target base size ip pp sp input pins extra ->
  Installed span b d base size sp ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  forall Q : state -> Prop,
  (forall w r t y bits v rest, NumericSpan b G input pins w r t y bits v rest ->
    (forall q, CodeOutside base size sp q -> dmem (machine v) q = dmem d q) -> Q v) ->
  ThroughBlock b d G base size sp input pins (NumericSpan b G input pins) Q.
Proof.
  intros Inputs Code G.
  pose proof (reader_context Inputs) as Ctx.
  exact (append_block (k:=26%nat) (S:=SpanResult b G input pins) Ctx Code
    (word_facts b G input pins) (ctx_word _ _ _ _ _ _ _ _ _ Ctx)
    (fun Write Table Match origin u => read_span b G input pins extra origin u Write Table Match)).
Qed.

End X64DriverRomSpan.
Print Assumptions
  X64RomBlock.block_step
  X64RomBlockFrame.live_store
  X64RomSpanBytes.op_339
  X64RomSpanBytes.op_344
  X64RomSpanSteps.prepare_steps
  X64RomSpanSteps.bound_steps
  X64RomSpanSteps.scan_steps
  X64RomSpanRun.read_span
  X64DriverRomBlock.reader_context
  X64DriverRomBlock.append_block
  X64DriverRomSpan.span_trace
  X64DriverRomSpan.checker_to_rom_span.
