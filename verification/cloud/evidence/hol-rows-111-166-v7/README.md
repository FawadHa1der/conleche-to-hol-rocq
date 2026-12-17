# Observe a recursive declaration with a free site

At row 115, the [previous run](../hol-rows-111-166-v6/README.md)
encountered a second free variable in the original quotation. HOL Light
generalizes the site separately in each clause for the specification,
then specializes each clause back to the same free variable.

The [observer](../../hol_knot_open_site.py) records the raw parse and
the public theorem. It checks the name, original quote digest, both
typed clauses, one fresh element type and the exact set of free
variables. It uses GEN and SPEC to check both directions and retains
the original HEAD, RENAME when needed, DECLARATION and full primitive
registration checks. The staged proofs and statements are unchanged.
The [review](review.py) derives the closure separately from the raw
terms and pins the first 336 theorem encodings from the failed run.

All [69 source and regression tests](tests.log) passed, including
both matching and renamed type schemes and rejection of malformed
events. The production prefix still ends at row 110. No mathematical
registration follows from these tests.

`proof_acceptance=false`, `full_port_complete=false`.
