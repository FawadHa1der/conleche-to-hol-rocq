# Standalone option arguments in the HOL extension

The [staging edits](../../hol_core_option_tactics.py) annotate the
payload of two `SOME` terms passed to `ISPECL` as `kexpr`.
The payload must agree with the expression result of the function
specialized by each tactic. A standalone quotation has no surrounding
application to constrain the type.

The original sources and all theorem quotations remain unchanged.
The [55 tests](candidate-tests.log) include inverse reconstruction and
the [preview](candidate-preflight.json) covers 56 rows. The new tactics
still need a live replay. No registration or kernel acceptance is claimed.
`full_port_complete=false`.
