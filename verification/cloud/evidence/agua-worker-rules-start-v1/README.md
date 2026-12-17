# Trace rule widths to producer calls

The [source comparison](comparison.json) adds sixteen modules and a report
with [89 queries](queries.json). AguaLPendingRuleStartResolved.both replaces
the rule width table with Histories. For each selected slice this requires
a producer history for rci_lvls_to, er_from_iw or promote_slice and the
necessary preservation up to handoff. Proving that the reached producers
and intervening writes supply these histories remains open.

Use the [combined report](../agua-worker-rules-audit-v1/README.md) for compilation.
No results are credited by this source comparison. `full_port_complete=false`.
