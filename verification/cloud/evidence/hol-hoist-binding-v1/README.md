# Separate the environment index from the hoist index

The checked [earlier run](../hol-linux-knot-65-110-v9/README.md)
registered `source_indexBuild` as a lookup of type
`constant_info list -> kname -> (num # constant_info) option`.
A [second reading](earlier.py) of that [authenticated stream](earlier.json)
checked the exact type and qualified theorem association.

Row 1364 uses the same spelling for a function of type
`kdeclaration list -> (kname # num) list`. In a staged copy only,
[the selector](../../hol_knot_hoist_binding.py) maps that identifier to
`source_hoistIndexBuild`. The [source inventory](preview.json)
retains both earlier modules and all ML names, including both qualified
`SOURCE_INDEX_BUILD` bindings. It changes three equations, two theorem
statements and two tactic quotations by the same identifier substitution.
Applying the inverse restores both complete source files and all
original observer associations. The longer identifier
`source_indexBuildFrom` remains intact.

The [29 tests](combined-tests.log) include a second mapping by line
number and typed counterexamples. The [initial invocation](tests.log)
named a missing test module. The rerun used the tail tests in
`test_hol_knot_final`.

For replay, apply `stage` to both exact original inputs, apply `bindings`
separately to each unit's declaration and export lists, and run
`check_kernel` alongside the complete registration and typed observer
checks. A separate reviewer must also invert the mapping and compare
the adjacent states. The source checks here grant no replay credit.
`proof_acceptance=false`, `full_port_complete=false`.
