This is a source-only design for four explicit helper build/freshness
transitions. It does not implement a dispatcher or authorize a command. Every
actual stage/default audit anchor, run identifier, resource cap, elapsed time,
output hash, observed dependency count and runtime verdict remains unfilled.
The accepted default trees and all frozen staging sources/evidence stay intact.

The intended success sequence is:

| State | One native command in its own unchanged Linux runner job | Required next independent evidence |
| --- | --- | --- |
| S0 | No build: authenticate the completed fresh source stage with the separately pinned v2 stage auditor | Actual completed default audits, staging receipt/source inventories and v2 stage audit; current fresh trees |
| S1 | Standalone con-leche `build ConLecheTests` | Exact post-build inventory, source/tool/Git frames, traces and warning review |
| S2 | The identical con-leche target with `--no-build --rehash` | Explicit S1→S2 metadata transition, unchanged compiled artifacts/traces, successful freshness |
| S3 | Con-agua's twelve explicit helper roots | Exact post-build project/Kraken inventory and complete trace/warning review |
| S4 | The identical con-agua roots with `--no-build --rehash` | Explicit S3→S4 metadata transition and successful freshness |

Each actual build/freshness job and its completed independent audit receive new
canonical evidence locations. Expensive audit replays also require an approved
serial/resource slot. The coordinator never holds a second copy of the shared
lock or starts nested runners: unchanged `linux_job.py` owns
`/workspace/.proof-linux/proof.lock` for each guarded job. No parallel dispatcher,
implicit skip, stale receipt reuse or automatic recovery is permitted.

The first mutation job must independently reproduce both actual default audits
and the actual v2 fresh-stage audit immediately before creating helper outputs.
Its plan binds those report bytes, their canonical finalized receipts, every
reviewed producer/control hash, the separate v2 auditor source hash, and the
stage source/Git inventories. Source-review reports cannot substitute for actual
completion. A missing con-agua actual audit, stage audit, review pin, resource
approval or expected predecessor is a failure before helper output creation.
The enclosing runner's diagnostic request/failure evidence may already exist;
it is never mistaken for a successful staging/build output.

After S1 creates `.lake` artifacts, the fresh-stage auditor cannot be replayed
unchanged. S0 becomes an authenticated historical predecessor. The next worker
must reproduce the *current predecessor transition audit*, verify the complete
immutable historical report/receipt/control chain, and compare the live tree
with that predecessor's post-inventory before writing. Historical verification
must use retained raw receipts, inventories, log/artifact bytes and the exact
producer/auditor versions; it must not pretend that old inode/mtime observations
can be recreated after an authorized metadata rewrite. In particular S3 relies
on the audited S2 state, with con-agua still fresh, not on rerunning S0 against
the already-built con-leche tree. Both accepted default audits remain current
and reproducible throughout.

New worker, coordinator and auditor implementations will have separate source
names and schemas. They must not repoint frozen default workers, bypass their
`defaultTargets` checks, patch their globals, or reuse the fixture worker's rule
that forbids legitimate compiler descendants. Implementation and synthetic
source review are required after this design; none is supplied by this document.

The source pins and selected toolchains are fixed:

- Con-leche commit `e3fd221f1e43826653e210ff725fb2cc3e0d93f0` uses
  `leanprover/lean4:v4.35.0`, installed `lean-4.35.0-linux`.
- Con-agua commit `25e131275d8e9df910c725eb770326f10a25a04e` and Kraken
  `ba12834902fd19e837c97d0e5ea585d41348ee7e` use
  `leanprover/lean4:nightly-2026-10-20`.
- Con-agua retains its own committed vendored sources and fixtures. Standalone
  con-leche is not substituted into its vendor tree. Kraken's exact manifest
  revision and official origin already match before every command.

S1's exact selected library is `ConLecheTests`, whose source root is
`tests/ConLecheTests.lean`. The TOML test driver names this library. This checks
the library closure; it does not run the project's shell test battery. S1 uses
the selected absolute Lake binary with arguments:

    --no-cache --rehash --verbose build ConLecheTests

S2 uses the same binary, project path, target and fixed compilation environment:

    --no-cache --no-build --rehash build ConLecheTests

S3/S4 invoke the newly staged `scripts/lake` through the exact pinned Python
binary with `-I -B`. Their ordered targets are:

| Kind | Target | Source root |
| --- | --- | --- |
| Module | `ConAgua.Checker.Prog` | `ConAgua/Checker/Prog.lean` |
| Module | `ConAgua.Checker.ProgTab` | `ConAgua/Checker/ProgTab.lean` |
| Module | `ConAgua.Checker.ProgI` | `ConAgua/Checker/ProgI.lean` |
| Module | `ConAgua.Compiler.Run` | `ConAgua/Compiler/Run.lean` |
| Module | `ConAgua.Compiler.Abi` | `ConAgua/Compiler/Abi.lean` |
| Module | `ConAgua.AsmFile.CrossCheck` | `ConAgua/AsmFile/CrossCheck.lean` |
| Module | `ConAgua.E2E.Check` | `ConAgua/E2E/Check.lean` |
| Module | `ConRon.Dump.Pins` | `vendor/con-ron/ConRon/Dump/Pins.lean` |
| Executable | `romgen` | `ConAgua/Rom/Gen.lean` |
| Executable | `e2e-l` | `ConAgua/E2E/Main.lean` |
| Executable | `e2e-ref` | `ConAgua/E2E/Ref.lean` |
| Executable | `e2e-diff` | `ConAgua/E2E/Diff.lean` |

S3 arguments are `--no-cache --rehash --verbose build` followed by exactly this
ordered list; S4 replaces the flags with `--no-cache --no-build --rehash` and
keeps the list unchanged. These are templates. Concrete absolute paths and
argv hashes cannot be filled until an actual fresh stage is accepted.

Each pair uses a stable reviewed compiler wrapper and path environment outside
the completed stage's `control` directory. Complete selected distribution
binaries, libraries, headers, scripts and internal link identities are verified
before/after; sharing these immutable tool inputs is not project-artifact reuse.
The environment fixes `LEAN_NUM_THREADS=1`, `LAKE_COLD=1`,
`LAKE_ARTIFACT_CACHE=false`, `LAKE_RESTORE_ARTIFACTS=false` and
`CLANG_NO_DEFAULT_CONFIG=1`. The fixed `cc` wrapper uses the selected bundled
Clang, `--no-default-config` and its verified header directory. `LEAN_CC` stays
unset as justified by the pinned toolchain. Reject ambient compiler, Lake,
Lean, workflow-selector, preload and Git configuration overrides. Fixed Git
configuration suppresses hooks/global config and unneeded network transports.
No elan dispatch, `lake update`, configuration override or package remediation
is part of these commands.

The helper controls, logs, new audit reports and retained before/after inventories
live under separately named external per-run/per-attempt roots. Completed stage
`control`, acquisition logs, raw receipts, source inventories, plans and reviews
are immutable. The stable pair environment has private real HOME/TMP/XDG paths;
HOME/config/cache remain empty except explicitly named, reviewed control files
outside them. Temporary regular files may exist under the pair's TMPDIR while
the command runs, but success requires an empty TMPDIR with its original
directory identity. No persistent private artifact cache, output map, shared
symlink, hardlink to another tree or source-side `__pycache__` is allowed.

The write boundary is an exact package/path contract:

| Area | Permitted transition |
| --- | --- |
| New con-leche checkout | Create only its `.lake/build` artifact subtree; a missing/empty `.lake/packages` may be represented, but no dependency may appear |
| New con-agua checkout | Create `.lake/build`; create/truncate only the zero-byte `.lake/scripts-lake.lock`; preserve `.lake/packages/Kraken` as the same source checkout |
| Kraken checkout | Create only its own `.lake/build`; no other package, source, manifest or Git mutation |
| Vendored con-leche/con-ron | No local `.lake` roots; their module artifacts belong to con-agua's package build tree |
| Con-agua private `_tmp` | Only `lake-cache-v2/logs/ConAgua/<16-lowercase-hex-depHash>.json` at completed boundaries; no `outputs`, `artifacts`, `lake-stage` or other mapping/cache state |
| All source files, manifests, toolchain selectors and `.git` trees | Identical bytes, file identities and stat metadata before/after; no blanket Git exception |
| Accepted default workspaces and selected installed toolchains | Fully unchanged; no Lake, generation, cleanup or permission change there |

All three committed configurations are TOML. Pinned `Load/Package.lean` selects
`loadTomlConfig`; compiled `.lake/config/<index>/lakefile.olean{,.trace,.lock}`
belongs to the separate Lean-config path and is not authorized here. No `.lake`
package/cache archive, `build.barrel`, cache download or `.ltar` output is authorized by these
commands. The normal commands do not request output-export tracking; cache
restoration/writing is disabled. Unexpected configuration/archive artifacts
stop acceptance rather than broadening a wildcard.

For each owned build subtree, the implementation must instantiate a finite
path registry from the exact package/module/library identities and selected
Lake version **before launch**, then check every observed path against it:

- `lib/lean/<module-path>.{olean,ilean,olean.server,olean.private,ir.sig,ir,trace}`;
  nightly additionally has the deferred-IR `ir.trace` family.
- `ir/<module-path>.setup.json`, `.c`, `.c.o.export`, `.c.o.noexport`; nightly
  additionally has `.irsetup.json`. LLVM `.bc`/`.bc.o` requires an explicitly
  justified selected-backend facet/capability branch, never suffix-based
  acceptance without the corresponding source/trace contract.
- Native library names/paths are exactly the pinned `LeanLib.staticLibFile`,
  `staticExportLibFile`, `sharedLibFile` and `Module.dynlibFile` functions applied
  to authorized owners. No arbitrary `*.a` or `*.so` rule is permitted.
  KrakenTactics sets `precompileModules=true`, so its actual native plugin facets
  must be represented rather than dismissed as unexpected executables.
- Con-agua has exactly the four selected `bin/{romgen,e2e-l,e2e-ref,e2e-diff}`
  executable roots. No Kraken default executable is requested. The standalone
  test library has no selected executable root.
- One `.hash` sidecar may belong to an authorized artifact; a native artifact's
  `.trace` is allowed only where the pinned facet builder emits it. This is not
  recursive permission for arbitrary `.hash.hash` or `.trace.trace` suffixes.
  Residual `.nobuild`, temporary, archive or unrecognized files are failures.

The registry describes allowed families, not fabricated actual dependency
counts. Root modules, expected facets and all observed source ownership must
be checked independently. The implementation must justify the observed Lake
dependency/facet graph from pinned module sources, setup/trace metadata and raw
commands, reject unrelated/unmapped outputs, and retain the entire project and
Kraken output inventory. Every actual module trace uses the pinned schema,
valid input/output descriptions and `synthetic=false`. Apply module-system
private/server/IR requirements to every observed module trace, not only the
explicit roots. Unresolved backend/name-mangling/path rules are implementation
prerequisites; they cannot become permissive fallback rules. No full dependency
closure or output count is asserted in this design.

Compiled root `.olean`, `.ilean`, required IR/C artifacts and all four helper
ELFs must be nonempty with exact hashes. Native linker/dependency metadata is
retained before any later execution of those helpers. The helper build itself
does not run generated checkers, regenerate assembly/pins or execute fixtures.

Freshness is a separate mutation transition, not a read-only probe. On success,
all compiled artifact, setup, trace and warning-store bytes and identities stay
unchanged. Only explicitly enumerated `.hash` sidecars may be created or have
mtime/ctime rewritten; existing sidecar bytes must stay identical. New sidecars
must be attached to a recognized existing artifact and validated against the
selected facet/hash contract. Con-agua's existing zero-byte script lock may
have its metadata rewritten while retaining device/inode/mode/link identity.
No trace regeneration, new module/native output, restored artifact or package
change is a successful freshness delta. A `.trace.nobuild` or nonzero exit is
a retained failure; the coordinator must not quietly rebuild to repair it.

Con-agua's cold wrapper always reconciles its private cache, so the forbidden
cache directories must be absent before *every* command. Cold mode also
harvests logs through `lean_warnings.py`. At completed boundaries, each stored
log must match the local nonsynthetic module trace and its depHash. Transient
`.tmp-PID` and link publication are allowed only inside that private log-store
write operation, with no leftovers or cross-tree links. Freshness should not
create warning-store entries because the compiled traces are unchanged.
Harvest covers only ConAgua/ConAguaAsm; independent review must also inspect all
actual ConRon, vendored ConLeche, Kraken and standalone test/dependency traces.
Do not run the warnings script's fallback elaborations or its thread pool.
Compiler errors and admitted declarations fail; any other warning needs an
explicit independent disposition before advancing, not a blanket ignore.

Creation of allowed directories legitimately changes some ancestor directory
mtime/ctime/size. The transition schema must enumerate precisely those existing
ancestors and preserve their device/inode/mode identity while accounting for
the new children. It must not compare S0's entire tree fingerprint literally,
nor excuse metadata changes to all source/Git directories. Immutable source
files, Git trees, staging controls and unrelated subtrees retain full identity
metadata. Directory additions/removals elsewhere are forbidden.

Each phase worker verifies the exact parent runner/interpreter/argv/request,
owned lock identity, canonical input/output map and approved resource policy.
Its one selected native command stays in the runner's process group; Lean,
Clang and Git descendants are legitimate during the command. Record raw stdout,
stderr, exact argv and constructed allowlisted environment (never an ambient
environment dump), PID/start/group identities, exit/signal outcome,
and outer resource/cleanup evidence. Hold the direct child unreaped through the
pre-reap visible descendant check: only that exact PID/start/group identity may
remain in state `Z` as the known direct-child sentinel. Reap it, then require
only the worker in its owned group and no other observed live/zombie descendants,
adopted children or escaped survivors. Reject unknown group members and observed
escapes. Finite `/proc` observations cannot prove the absence of a never-observed
double-fork escape; this is an observational cleanup gate, not exhaustive OS
isolation. No build timeout or nonzero result is an
expected fixture verdict. The unchanged runner remains authoritative on resource
stops, incomplete worker records and cleanup failures.

The independent post-phase auditor authenticates canonical finalized receipts,
every raw buffer/hash, the exact before/after inventories, immutable source/Git/
control/tool/default frames, target artifacts, all traces/warnings and the
transition's precise allowed delta. It validates visible memory/OOM/RSS/group
history and rejects primitive-type or stop/completion contradictions. All
provenance callbacks finish before one filesystem-only terminal closure check;
the result returns retained anchors rather than freshly read unchecked hashes.
This must carry forward v2's complete transitive default-control anchors and
selected-tool link scope. It is not an atomic global filesystem snapshot.

Before any authorized rewrite, retain the predecessor's receipt, complete
inventory, logs and any bytes whose path will change, under new immutable
evidence paths with verified content hashes. Metadata observations are retained
as observations, not reconstructed historical inode claims. Neither success
nor failure permits overwriting an earlier receipt or cleanup in accepted
default/staging controls. A failed/partial phase blocks automatic continuation;
a concrete separately reviewed recovery or new fresh stage is required.

S4 is an audited helper-build checkpoint, not the final helper/generation freeze.
Later generator commands require separately reviewed transitions in the same
built absolute paths; their outputs go to external fresh artifact roots and
never overwrite committed assembly/pins. Final helper-tree immutability begins
only after those authorized generation phases and their final audit. Build and
differential evidence do not establish compiler/ISA semantics or the complete
verification port. All proof/correspondence/full-port acceptance stays false.
