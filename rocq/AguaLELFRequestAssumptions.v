(** Report the assumptions of the request proofs together. Each separate
    query would traverse the same linked checker and decoder proofs. *)
From ConLeche Require Import
  AguaLProtectedTriple
  AguaLELFWholeGuard
  AguaLELFOutput
  AguaLELFCallerOutput
  AguaLELFPLT
  AguaLReasonWord
  AguaLSourceOutput
  AguaLELFSourceOutput
  AguaLPrintedArgs
  AguaLELFPrintRequest
  AguaLELFRequestImage.

Print Assumptions
  AguaLProtectedTriple.protected_triple
  AguaLELFWholeGuard.whole_guard_status
  AguaLELFOutput.whole_output
  AguaLELFCallerOutput.caller_output
  AguaLELFCallerOutput.default_caller
  AguaLELFPLT.caller_dispatch
  AguaLReasonWord.bounded
  AguaLReasonWord.failure
  AguaLSourceOutput.source_accept_iff
  AguaLSourceOutput.classify_call
  AguaLSourceOutput.accept_pointer
  AguaLSourceOutput.fuel_exhaustion
  AguaLELFSourceOutput.whole_source_output
  AguaLPrintedArgs.read_arguments
  AguaLELFPrintRequest.sequential
  AguaLELFRequestImage.linked_image
  AguaLELFRequestImage.linked_exact
  AguaLELFRequestImage.linked_pins
  AguaLELFRequestImage.sequential_file
  AguaLELFRequestImage.default_file
  AguaLELFRequestImage.phase_a_file.
