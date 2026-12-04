# Failed Main prefix V3 independent source review

The narrow V3 archive-sidecar correction passes independent source review.
This is source and synthetic-fixture evidence only. It does not authorize a
preparation run or accept any original or new proof generation.

The preserved writer adds `preservation/inventory-before.json` after the
inventoried generation and external members. The file is outside its own
`entries` map. V2's fixture omitted it and V2 rejected it in the real preparation
attempt. V3 keeps the original archive and V2 controls unchanged, and requires
exactly this one additional logical member. No other preservation name is
admitted. The sidecar cannot also occur in the inventory map.

I checked every input in the candidate's 26-entry source/control freeze and the
separately added scope document. Normalized AST comparison establishes that
only `verify_archive` changes semantically in the common module. After V3
filenames, schema names and source-pin constants are normalized, the producer
and completed-result auditor have identical ASTs to V2. The nine-field origin
specification retains its V2 schema; newly emitted records and source guards
use V3 identities. Resource limits, command order, original failed status,
lineage reconstruction, private environment and all false acceptance flags are
unchanged.

The new member must have the literal name, ordinary regular-file type, no link
target or sparse representation, the exact bound inventory size and byte hash,
and matching mode, UID, GID and mtime. The PAX dictionary must contain only the
writer's literal `str(stat.st_mtime)` field. This matches the historical Python
writer's float-derived timestamp representation; it does not claim nanosecond
precision in the archive. The inherited audit separately retains the source
file's inode and nanosecond mtime/ctime, path binding and bytes through final
rechecks. The complete logical member-set comparison now includes the mandatory
sidecar. Existing generation/external validation remains intact.

Eight independently written, guarded synthetic cases passed with a collected
exit 0: full new-layout validation and retained sidecar anchoring; a current
inventory hardlink; a reserved-name collision inside the inventory; dot-prefix
and doubled-separator aliases; an equal numeric but noncanonical PAX timestamp;
current mode mismatch; and late sidecar byte mutation checked through the
returned audit. Process creation, proof commands, locks and live proof/resource
paths were blocked by the fixture guard. The candidate remained unchanged
before and after these tests.

The author's separate 18-case archive report is retained and reports success.
The inherited author suite was still running when this review was prepared;
its final result is a separate prerequisite for the root's execution decision.
No actual archive scan, prefix/object read, preparation, compiler, dependency
tool or kernel command was performed by this reviewer. A fresh concrete launch
recipe, root review and measured admission remain required. Any future
certificate applies only to a separately checked closed prefix; the failed
Main run remains failed. `usable_as_origin=false`, `proof_acceptance=false`,
and `full_port_complete=false`.
