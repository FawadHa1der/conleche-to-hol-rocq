The selected initial-capture ledger is ledger-v4.json. It separates the actual
SC plus H capture prerequisites from the later U/K/R boundary and writer gates.
The unchanged provider sum is 2,079,121,690 bytes, leaving 68,361,958 bytes under
its 2 GiB accounting limit. This is distinct from total Python heap or RSS.

The ledger keeps bootstrap copies, chunks plus joined leaves, result/history
encodings, context references, row journals, final journal reads, parsed objects,
namespaces and failure retention separate. Independent review corrected the
streaming assignment transition to two 1 MiB blocks, and required an explicit
row-serialization allowance. Version 4 also identifies the existing context
reference reserve and the fixed metadata/outcome encodings. Its conservative
formulas are conditional source accounting, not measured peaks or hard heap
bounds. The issuer retains its single fresh 11 GiB headroom / 4 GiB disk check;
the capture source has no continuous RSS or time watchdog.

Versions 1 through 3, their exact source programs and actual tool returns remain
preserved. Version 2 condenses verbose per-leaf check labels without changing
arithmetic; version 3 adds row serialization; version 4 completes the explicit
metadata/context disclosures. No runtime consumer was loaded, no operational
history/result/summary was written, and no request or capture was performed.
Root must decide initial-stage admission and collect all actual evidence.

All checked source/metadata maps here are offline analysis provenance. They are
not a request to recursively append authoring ledgers to runtime U. Every
explicit runtime reader and selected authority map remains a later obligation.
full_port_complete=false.
