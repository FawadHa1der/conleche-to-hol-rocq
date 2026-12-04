This source increment implements a pure model of selected helper artifact paths,
facet reachability and inventory transitions. It implements no dispatcher,
worker, filesystem reader, actual audit, capability query or process operation.
Its functions consume explicit in-memory bytes and metadata. A true
`pure_transition_valid` result does not authenticate those observations or permit
a build. Every actual default/stage audit, capability observation, run anchor and
resource approval remains unfilled in the companion source plan.

`Catalog` verifies complete Lean-source membership and supplied source hashes,
parses the pinned header grammar's ordinary ASCII identifiers, and resolves
package/library ownership from TOML roots and globs. Reverse library lookup
matches `Package.findModule?`. Unsupported imported identifiers, missing source
roots, conflicting selected-glob contexts, unknown imports, cycles, duplicate
cross-package library names and unselected code-generation configurations fail.
The ordinary nested-comment/header parser is a bounded implementation of the
selected source syntax, not a general Lean parser.

The catalog's supplied source inventory, configuration bytes and external tool
module names still need authentication against the preserved exact pins by a
future runtime layer. They are not trusted because a caller supplied a matching
digest. Only source parsing was exercised against the pinned project sources;
no concrete artifact registry was instantiated for those distributions.

`artifact_registry` computes a finite fixed point of explicit module/library/
executable roots, local imports, precompiled module plugins and shared-library
requirements. Same-library member collection stops at each foreign-library edge;
it does not filter a global transitive closure after crossing other libraries.
The registry records each artifact owner, originating facet and reachability
reasons. Extra artifacts cannot be authorized by adding a suffix or editing the
returned map: transition validation regenerates the map from its explicit target
and capability inputs.

The selected Linux default/C native facets resolve to `.c.o.export`, including
the executable's default non-interpreter link route. That route selects `o`,
which selects exported C objects on Linux. No explicit no-export, static-library,
LLVM-object, archive or arbitrary plugin facet is requested by this helper
closure, so `.c.o.noexport`, `.bc.o`, `.a`, `.ltar`, `.nobuild` and recursive
`.hash.hash`/`.trace.trace` families are absent. The code models no Windows/macOS
path or package/bootstrap variant.

Native names use the pinned Lean string and Name mangling algorithms, including
ASCII-only alphanumeric tests, underscore escaping, Unicode scalar encodings and
disambiguation markers. Package IDs are the original package names. Shared
libraries use `.lake/build/lib/lib<stem>.so`; module plugins use
`.lake/build/lib/lean/<stem>.so` without `lib` or the unused `-1` suffix. Native
sidecars append `.trace`/`.hash` to the complete artifact filename.

LLVM capability and selected C backend are separate. A capability map must have
one primitive boolean per package; `None`, `0`, missing and extra entries fail.
When true, `.bc` and its descriptor/hash are required in addition to C output;
the selected native facet still consumes C. The installed distributions expose
`hasLLVMBackend()` as an opaque runtime capability, so their actual values are
null. A separately authorized and pinned observation must supply them before
any concrete registry or launch. No label/default inference is permitted.

Both selected TOMLs omit `compiler.postponeCompile`. The present contract rejects
that option instead of granting unused nightly `.ir.trace`/`.irsetup.json`
families. The source documents nightly deferred-codegen semantics, but this
implementation does not silently accept a deferred elaboration-only trace as a
complete helper IR build. Every reachable local module in this selected model
has the IR-required facet. Module-system sources therefore require server/private
oleans, IR signature and IR; non-module sources have their smaller exact set.

The exact official runtime hash sources were acquired at the full Lean commits
recorded in the two installed version headers. Their source evidence is frozen
separately under `evidence/lean-runtime-hash-sources-v1`. Binary Lake file hashes
are `mix64(1723, MurmurHash64A(bytes, seed=11))`, with the selected x86_64
little-endian word loads and UInt64 wraparound. Lake's outer mixer uses XOR with
the multiplier where Murmur's inner loop performs its second multiplication.
Text hashing first decodes valid UTF-8 and replaces CRLF pairs with LF. Sidecars
are exactly sixteen lowercase hex bytes without a newline. SHA-256 remains the
separate evidence/content identity algorithm.

Current build traces require the pinned schema, explicit nonsynthetic status,
canonical hash values and nested ordered input-pair shape. Module output
descriptors must exactly match the registered artifact bytes and ordered olean
parts. Native descriptor extensions are `o`, `so`, or empty for executables,
regardless of physical filename suffix. Duplicate JSON keys, nonfinite numbers,
unexpected descriptor fields and mismatching sidecars are rejected.

This increment does not recompute the complete Lake dependency hash from source,
options and tool inputs, validate setup-file semantics, or accept warnings. Setup
payloads are currently bound by their bytes and JSON-object shape. The anonymous
executable-root library and the named ConAgua library agree on the path/facet
fields used here; this is not a claim that all Lean options agree. In particular
`allowNonModules` differs. The future completed-phase auditor must bind setup
paths/options/imports/plugins, command inputs, no-build freshness and warning
dispositions separately. The returned result explicitly records all these
acceptance limits.

The before/after checker requires complete, link-free staged source/Git/control
observations with canonical paths, primitive stat values and regular unshared
files. Every pinned tracked source entry must occur in the predecessor. The
selected package's unrelated files, caches and empty directories are rejected.
The predecessor's unrelated authenticated frames stay unchanged. Accepted
default trees and selected tool prefixes, including authenticated internal tool
symlinks, remain a separate immutable-frame and terminal-closure obligation for
the future auditor; this pure model never scans or follows them.

A build requires absent build directories and produces the complete source-derived
artifact set. A freshness transition retains compiled/setup/trace/log bytes and
identity; only recognized sidecar timestamps and the zero-byte con-agua script
lock timestamps may change. Directory identity is preserved; only ancestors
needed for authorized children/leaf changes may change timestamps/size, and link
count changes must match newly added direct subdirectories. Unregistered files,
deletions, hardlinks, links, replaced inodes and source/Git/control changes fail.

Con-agua's warning harvester writes a store record even for an empty log. The
contract derives exact filenames from each ConAgua/ConAguaAsm trace depHash and
requires the source-relative `.lean` module path and the exact non-trace log
entries. It neither runs fallback elaborations nor accepts an error/warning as a
successful logical result. Private cache/output-map and temporary publication
residue are refused at completed boundaries.

Isolated fixtures block real process creation, shell execution, flock and file
opening after loading the test module. They exercise both capability branches,
path/hash/trace integrity, source ownership, plugin naming, the foreign-library
edge regression, inherited caches, immutable frames and narrow metadata deltas.
Source-only catalog construction checked the current pinned source syntax;
reported catalog sizes are model counts, not observed builds or proof results.

Remaining integration work is explicit: pinned caller/input authentication,
actual capability evidence, exact four phase bindings, actual default/stage/
predecessor audit gates, filesystem readers and terminal guards, process/resource
receipts, complete setup/dependency/warning review, and independent runtime
auditing. No such component is implemented or authorized by this increment.
`full_port_complete` and all runtime/proof acceptance remain false.
