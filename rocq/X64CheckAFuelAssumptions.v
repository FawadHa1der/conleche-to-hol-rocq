(** One assumption traversal for the whole selection. The report
    must print a closed context before any kernel review. *)
From ConLeche Require Import AguaLRunFuelRef
  X64CheckAFuel
  X64CheckAComparison
  X64DriverCheckAComparison.

Print Assumptions ConLeche.AguaLRunFuelRef.AguaLRunFuelRef.bind_more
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
