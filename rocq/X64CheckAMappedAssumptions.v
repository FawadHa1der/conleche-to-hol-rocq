(** One assumption traversal for the whole selection. The report
    must print a closed context before any kernel review. *)
From ConLeche Require Import X64CheckAReservedStops
  X64CheckAReservedOutcome
  X64CheckANamesOutcome
  X64DriverCheckAMapped.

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
  ConLeche.X64DriverCheckAMapped.X64DriverCheckAMapped.mapped_outcome.
