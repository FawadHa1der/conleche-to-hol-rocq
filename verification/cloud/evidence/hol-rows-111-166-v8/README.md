# Match fully polymorphic declarations in the HOL replay

The [previous replay](../hol-rows-111-166-v7/README.md) reached the
first of three direct definitions with multiple independent generated
type variables. The [observer](../../hol_knot_multi_types.py) pins the
three quotations and their principal type schemes. For each fresh
parse it validates a disjoint bijection of two, three or two type
variables, respectively. It checks the complete proposition in both
directions and retains the original declaration and registration
checks. The source formulas and proofs are unchanged.

The [separate review](review.py) checks both complete term trees and
matches the 362 earlier theorem records to the archived replay. All
[73 tests](final-tests.log) passed before launch. These tests give no
registration credit.

`full_port_complete=false`.
