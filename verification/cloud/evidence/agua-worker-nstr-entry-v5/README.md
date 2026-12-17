# Use the explicit pool primitive names

The [fourth trial](../agua-worker-nstr-entry-v4/README.md) reached
the path induction. Instantiate the pool membership check with
`spn_ls` and `str_ls1` from the corresponding call cases before
applying reflexivity. Keep both narrowed argument obligations.

The [plan](retry-plan.json) rehashes all 4,065 sources and reparses
one changed module. The driver checks both dependency
reports, pins and matching compiler origins again.

`proof_acceptance=false`, `full_port_complete=false`.

## Compiler result

The [driver](verify-driver.log) exited successfully. The [origin
review](check-origins.log) verified all 4,065 compiler results across
53,900 files. There were 4,062 matching reuses and 3 new
compiles. No modules failed or were blocked. The [archive](verify.json)
matched all 8,195 files. The new objects are [saved separately](new-compiler-outputs.tar.gz.sha256).

This completes compilation of all 40 sources outside the prior kernel
request in the smaller selection. The last three are the producer
inputs, six sites and worker entry. The pair of worker calls still
requires the initial list widths, pin width, graph and table conditions
and ordered flow. The [interner outcome](../agua-worker-nstr-entry-v4/README.md)
remains conditional and admits exhaustion. Next include the handoff
and the typed observation from the [larger draft](../agua-worker-nstr-guard-v1/README.md).
These additions await recursive kernel checking. `full_port_complete=false`.
