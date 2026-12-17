(** One assumption traversal for the whole selection. The report
    must print a closed context before any kernel review. *)
From ConLeche Require Import X64CheckAReservedStops
  X64CheckAReservedOutcome
  X64CheckANamesOutcome
  X64DriverCheckAMapped
  AguaLRunFuelRef
  X64CheckAFuel
  X64CheckAComparison
  X64DriverCheckAComparison.

Print Assumptions ConLeche.X64CheckAReservedStops.X64CheckAReservedStops.stopped_run
  ConLeche.X64CheckAReservedStops.X64CheckAReservedStops.plain_stop
  ConLeche.X64CheckAReservedStops.X64CheckAReservedStops.abort_stop
  ConLeche.X64CheckAReservedStops.X64CheckAReservedStops.finished_stop
  ConLeche.X64CheckAReservedStops.X64CheckAReservedStops.guarded_outcome
  ConLeche.X64CheckAReservedOutcome.X64CheckAReservedOutcome.reader_bounds
  ConLeche.X64CheckAReservedOutcome.X64CheckAReservedOutcome.calls_outcome
  ConLeche.X64CheckAReservedOutcome.X64CheckAReservedOutcome.list_outcome
  ConLeche.X64CheckANamesOutcome.X64CheckANamesOutcome.full_reserved
  ConLeche.X64CheckANamesOutcome.X64CheckANamesOutcome.first_error
  ConLeche.X64CheckANamesOutcome.X64CheckANamesOutcome.first_stop
  ConLeche.X64CheckANamesOutcome.X64CheckANamesOutcome.second_stop
  ConLeche.X64CheckANamesOutcome.X64CheckANamesOutcome.pair_outcome
  ConLeche.X64CheckANamesOutcome.X64CheckANamesOutcome.names_outcome
  ConLeche.X64DriverCheckAMapped.X64DriverCheckAMapped.reader_setup
  ConLeche.X64DriverCheckAMapped.X64DriverCheckAMapped.trace_outcome
  ConLeche.X64DriverCheckAMapped.X64DriverCheckAMapped.mapped_outcome
  ConLeche.AguaLRunFuelRef.AguaLRunFuelRef.bind_more
  ConLeche.AguaLRunFuelRef.AguaLRunFuelRef.invoke_more
  ConLeche.AguaLRunFuelRef.AguaLRunFuelRef.step_more
  ConLeche.AguaLRunFuelRef.AguaLRunFuelRef.exec_more
  ConLeche.AguaLRunFuelRef.AguaLRunFuelRef.run_more
  ConLeche.X64CheckAFuel.X64CheckAFuel.source_depth
  ConLeche.X64CheckAFuel.X64CheckAFuel.source_ref
  ConLeche.X64CheckAFuel.X64CheckAFuel.source_cases
  ConLeche.X64CheckAFuel.X64CheckAFuel.source_exhausted
  ConLeche.X64CheckAFuel.X64CheckAFuel.active_first
  ConLeche.X64CheckAComparison.X64CheckAComparison.value_reply
  ConLeche.X64CheckAComparison.X64CheckAComparison.error_reply
  ConLeche.X64CheckAComparison.X64CheckAComparison.compare_reply
  ConLeche.X64DriverCheckAComparison.X64DriverCheckAComparison.compare_outcome
  ConLeche.X64DriverCheckAComparison.X64DriverCheckAComparison.mapped_comparison.
