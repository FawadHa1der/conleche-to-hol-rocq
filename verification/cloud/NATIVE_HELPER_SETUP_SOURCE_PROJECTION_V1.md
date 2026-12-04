# Source-only helper setup projection

The root-reviewed frozen semantics V3/core V2 are projected over the same
source-derived 560/442 helper closures. This calculation does not read or
validate actual setup metadata, trace metadata, artifacts, defaults, stages,
capabilities or tool runtime values. It does not execute Lean, Lake, a native
binary, an auditor, a subprocess or a lock. Runtime/proof/full-port acceptance
remain false.

The retained-buffer launcher binds the exact projection driver bytes before
execution. The driver retains and verifies all four semantic implementation
buffers, the fixed helper target plan, frozen source-context calculation and
source-review records. It loads only `.lean` sources and the three package
configuration files (`lakefile.toml`, `lake-manifest.json`, `lean-toolchain`)
from inventory-pinned con-leche, con-agua and Kraken source trees. Each retained
byte buffer is hashed against its original inventory; both the actual read
digest and expected digest are recorded. No Git/build directories are scanned.

After retention, real filesystem/process/network/lock operations are blocked.
The four code modules execute from their retained buffers. Artifact registry,
ToolFacts construction, trace/output derivation, artifact-byte/tool getters,
and actual setup/trace checking interfaces are also blocked. Setup derivation
uses explicit hypothetical canonical roots `/HYPOTHETICAL/con-leche` and
`/HYPOTHETICAL/con-agua`, with the latter's canonical hypothetical Kraken
subdirectory. No ToolFacts, artifact bytes or capabilities are supplied.

Literal target order is rederived from the frozen helper phase plan and source
configuration. The selected source-context map must equal the frozen map on
every `(package, module, context, source path, source SHA256)` row, with exactly
560 and 442 distinct modules. Every selected module is projected exactly once.
The report stores each exact hypothetical setup value, its canonical-JSON
SHA256 and source display path; these are source-model values, not observed
metadata or dependency hashes. Nonlocal imports remain explicitly unresolved.

All input-load, constructor and per-module failures are reported with exact
messages and traceback code locations without reopening source via linecache.
A failed workspace never counts as complete; any attempted guarded operation
also rejects overall completion. No failed source is edited or silently skipped.
The report's source identities refer to retained buffers, not a filesystem
atomic snapshot or a claim that source paths stayed unchanged after retention.

The initial controls manifest is immutable. After independent source review,
the permitted projection writes separate stdout/stderr evidence. A new result
manifest will bind those outputs and the original controls; the controls
manifest is never updated to conceal a failed attempt. All source-corpus
failures remain evidence. Source-projection success would establish only that
this restricted model covers these retained source closures, not actual build
freshness, compiler correctness or execution correspondence.
