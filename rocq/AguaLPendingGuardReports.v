(** Check the combined assumptions of these exported theorems. *)
From ConLeche Require Import
  AguaLPendingSourceFailure
  AguaLPendingRowFailure
  AguaLPendingBvarCalls
  ExportValueFvars
  ExportFastValueFvars
  AguaLPendingParsedFvars
  AguaLPendingGuardFvars
  AguaLPendingGuardBounds
  AguaLPendingBoundCalls.

Print Assumptions
  AguaLPendingSourceFailure.failed
  AguaLPendingSourceFailure.explain
  AguaLPendingSourceFailure.first
  AguaLPendingSourceFailure.propagate
  AguaLPendingSourceFailure.failure
  AguaLPendingRowFailure.reached
  AguaLPendingRowFailure.conflict
  AguaLPendingRowFailure.installed
  AguaLPendingBvarCalls.read_only
  AguaLPendingBvarCalls.memo
  AguaLPendingBvarCalls.trace
  ExportValueFvars.expression
  ExportValueFvars.declaration
  ExportValueFvars.apply_line
  ExportValueFvars.lines
  ExportFastValueFvars.bytes
  ExportFastValueFvars.parsed_chunks
  AguaLPendingParsedFvars.builtin
  AguaLPendingParsedFvars.prepared
  AguaLPendingParsedFvars.theorem_value
  AguaLPendingParsedFvars.pending
  AguaLPendingGuardFvars.free
  AguaLPendingGuardFvars.predicates
  AguaLPendingGuardBounds.loose
  AguaLPendingGuardBounds.checks
  AguaLPendingBoundCalls.matched
  AguaLPendingBoundCalls.calls.
