# Explicit register updates and grouped assumption reports

[Selection](delta.json) keeps all 3,200 modules and import lists from
the [timed attempt](../agua-guards-and-map-v2/README.md).
The modified X64MainMapFlags proof rewrites the unrelated RCX and
R14 writes in the first subgoal and the same-register read in the second.
The flag predicates and instruction semantics are unchanged.
[The grouping check](check_groups.log) verifies 41 report names
in their original order across 13 files with identical proof bodies.
[The 189 tests](tests.log) cover the two x64 byte inspections,
driver, recovery and archive code. These checks do not establish
the theorems. `full_port_complete=false`.
