# Trace pending failures and promotion

This [plan](plan.json) refreshes the [previous selection](../agua-source-pending-v1/README.md)
after the [source error audit](../agua-source-aborts-v2/README.md).
The 1,040 modules, 10,459 import edges and three targets are unchanged.
Only AguaLNoVerdict has a new source digest. The aim is to identify the
actual inner call behind a tagged pending failure, prove the marker
property and preserve the live prefix of pending records on promotion.

First compile against the verified error, driver, reset, anonymous
name and writer origins. Use the [integrated check](../agua-pending-verdict-v3/README.md)
for recursive audit credit. `full_port_complete=false`.
