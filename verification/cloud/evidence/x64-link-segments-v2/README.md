# Intermediate segment experiment

The [first generator](../x64-link-segments-v1/README.md) produced a
validBlock conversion costing 13.797 seconds to refine and 13.216
seconds to close for chunk 0450. Passing the four equalities separately
in this intermediate [generator snapshot](generator.py.txt) still took
14.367 and 14.494 seconds. The bottleneck was conversion of the parsed
directive lists. Both trials stopped at 45 seconds. The
[archive and review](../x64-link-segments-v3/README.md) preserve the
failed inputs, receipts and timings.

The [manifest](manifest.json) and [three finite tests](tests.log) only
describe generation. `full_port_complete=false`.
