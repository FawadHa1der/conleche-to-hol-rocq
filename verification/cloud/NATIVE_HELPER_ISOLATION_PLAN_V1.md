Use independent cold builds from pinned sources in fresh helper checkouts.
Do not copy project build artifacts. This is a source-only proposal: no checkout,
copy, build, actual audit, dispatcher or permission change was performed.

The accepted default-build trees stay at their existing paths:

    /workspace/.proof-native/native-builds/v1/con-leche
    /workspace/.proof-native/native-builds/v1/con-agua

Their `.lake`, dependency build trees, warning stores, sources and existing
metadata remain unchanged. Do not run Lake, tests, generators, freshness probes,
cleanup, chmod or worktree helpers there. The existing auditors rehash the
complete current output trees and compare their source metadata and warning
store with the original inventories. Even adding a new valid artifact can make
that equality fail. Reading through the pinned read-only auditors is allowed
when root schedules the prerequisite replay; it has not been done for this plan.
Con-agua's completed default build and audit are still a hard prerequisite.

Lake is not read-only under the suggested flags. In both pinned versions,
`--rehash` writes `.hash` files and an out-of-date `--no-build` action can write
`.trace.nobuild`. The con-agua `scripts/lake` wrapper unconditionally calls
`reconcile`, including in cold/no-build mode; this can delete local artifacts,
traces and hash sidecars. Cold builds also publish warning logs. The wrapper
overwrites `LAKE_CACHE_DIR` with the Git toplevel's `_tmp/lake-cache-v2`, and its
`env` branch removes `LAKE_ARTIFACT_CACHE` even when `LAKE_COLD=1`. Thus an
external cache environment setting alone does not isolate an accepted checkout.

Proposed layout for a new, explicitly chosen run identifier:

    /workspace/.proof-native/native-followon-builds/v1/RUN/con-leche
    /workspace/.proof-native/native-followon-builds/v1/RUN/con-agua
    /workspace/.proof-native/native-followon-builds/v1/RUN/con-agua/.lake/packages/Kraken
    /workspace/.proof-native/native-followon-builds/v1/RUN/control
    /workspace/.proof-native/native-followon-artifacts-v1/RUN/generated
    /workspace/.proof-native/native-followon-artifacts-v1/RUN/link
    /workspace/.proof-native/native-followon-artifacts-v1/RUN/fixtures

`RUN` is a fresh canonical component, not a literal runtime default. No path or
ancestor may alias an accepted tree. Each checkout has a real private `_tmp`
directory; each command has private HOME, XDG, TMP, wrapper and log directories.
Do not use `scripts/new-worktree.sh`, a linked worktree, a shared `_tmp` symlink,
`cp -al`, references/alternates to an old Git object store, or artifact-cache
hardlinks. A top-level `buildDir` override alone is insufficient: every package
has its own build directory and the wrapper's other state is rooted at Git
toplevel. Keep the new checkout at the same absolute path throughout its build,
generation and final audit; do not relocate it afterward.

Future source acquisition can use independent Git clones from already pinned
local repositories with `--no-local --no-hardlinks --no-checkout`, followed by
detached checkout of the exact commit. Record that local acquisition honestly;
setting the new clone's origin to the official upstream URL is metadata, not a
claim of a new network download. Reject alternates, shared Git dirs, symlinked
source roots and any copied build/cache/config artifacts. Authenticate the
complete tracked path set and every source byte against the existing frozen
inventories, then record **new** before/after source stat inventories for the new
checkouts. New inode/timestamp metadata must not be equated with the old tree's
metadata. Preserve the accepted original trees' before/after checks separately.

The exact source pins remain:

- Standalone con-leche `e3fd221f1e43826653e210ff725fb2cc3e0d93f0`, 1,585 tracked files.
- Con-agua `25e131275d8e9df910c725eb770326f10a25a04e`, 2,458 tracked files.
- Kraken `ba12834902fd19e837c97d0e5ea585d41348ee7e`, 212 tracked files, cloned into
  the new con-agua dependency location with no inherited Kraken `.lake`.

Both committed package manifests are retained byte-for-byte. Con-leche has no
dependency; con-agua has exactly Kraken, and Kraken has no transitive packages.
Con-agua's vendored sources remain exactly its committed bytes; do not replace
its older con-leche vendor tree or fixture pin with the standalone checkout.

The existing installed Lean distributions can be shared as immutable, fully
pinned **tool inputs**. Use 4.35.0 only for standalone con-leche, and nightly
2026-10-20 only for con-agua/Kraken. Their bundled standard-library artifacts are
part of the verified distribution, not reused project outputs. All project and
Kraken `.lake/build`, module archives, configuration caches, output mappings,
traces and hash sidecars must be absent initially. The only initial con-agua
`.lake` subtree is its newly cloned package source location.

Build the requested target closures independently; a duplicate full default
build is not necessary merely to obtain helper artifacts. The unchanged
accepted default-build audits remain prerequisites. The helper build must
compile all project/package dependencies its explicit roots require, and its
scope must not be reported as another full default-target replay.

For standalone con-leche, the TOML test driver is the `ConLecheTests` library,
with `srcDir=tests`. Pinned Lake's `Package.test` calls `runBuild lib.fetch` for a
library test driver; it does not run the whole shell battery. In the **new**
checkout, use the exact pinned Lake binary with:

    lake --no-cache --rehash --verbose build ConLecheTests
    lake --no-cache --no-build --rehash build ConLecheTests

A separately recorded `lake --no-cache --no-build --rehash test` may confirm the
test-driver selection in that same new tree. It is still a library-build check.

For con-agua, use the new checkout's pinned wrapper and exact roots:

    scripts/lake --no-cache --rehash --verbose build ConAgua.Checker.Prog ConAgua.Checker.ProgTab ConAgua.Checker.ProgI ConAgua.Compiler.Run ConAgua.Compiler.Abi ConAgua.AsmFile.CrossCheck ConAgua.E2E.Check ConRon.Dump.Pins romgen e2e-l e2e-ref e2e-diff
    scripts/lake --no-cache --no-build --rehash build ConAgua.Checker.Prog ConAgua.Checker.ProgTab ConAgua.Checker.ProgI ConAgua.Compiler.Run ConAgua.Compiler.Abi ConAgua.AsmFile.CrossCheck ConAgua.E2E.Check ConRon.Dump.Pins romgen e2e-l e2e-ref e2e-diff

`ConRon.Dump.Pins` resolves under `vendor/con-ron`, not the checkout root.
Invoke the wrapper through pinned Python `-I -B`, with `LEAN_NUM_THREADS=1`,
`LAKE_COLD=1`, `LAKE_ARTIFACT_CACHE=false`, `LAKE_RESTORE_ARTIFACTS=false`, no
ambient path/compiler/workflow overrides, and the reviewed no-default-config
Clang/header wrapper. Reject private `_tmp/lake-cache-v2` content other than its
expected warning logs. `--no-cache` alone disables package build-cache downloads,
not the independent artifact cache. All commands remain separately guarded by
the unchanged runner, shared serial lock and reviewed live-reserve policy.
Resource caps still need root review; no additional resource approval is implied.

Generation runs only from this same new source/build tree. Send generated
assembly, pins, program dumps and cross-check output to fresh external artifact
directories; never overwrite either checkout's committed `checker.s`, pins or
source files. Before each generator, require the preceding exact helper-target
freshness gate and bind its complete current dependency artifacts. Preserve
every actual command and output. The helper tree is a mutable, isolated pipeline
workspace until the final helper/generation audit: do not issue an immutable
current-tree acceptance report and then silently mutate it with later phases.
Record intermediate inventories and intentional transitions; final acceptance
binds the post-generation tree. Any unexpected replacement/removal, source
change, synthetic/restored trace, extra package or warning remains a failure.
After that final freeze, later jobs may read audited binaries/artifacts but must
not invoke Lake again in the frozen helper tree; another build requires another
explicit stage or independently reviewed transition.

The existing frozen default worker and auditors cannot simply be repointed:
their project/native prefixes, canonical evidence roots, exact default target
lists, commands and expected inventories are part of their hashes/contracts.
A future separately named helper worker/auditor must support the new roots and
explicit helper scope, preserve their full source/tool checks, and independently
audit package manifests and all inputs. In particular, the pinned wrapper's
source snapshot actually omits `lake-manifest.json` and nested `.lake/packages`
despite broader docstring wording. No frozen worker, source recipe or auditor
was changed here.

An artifact-copy alternative remains **uncleared**, not declared impossible.
Lake's input hash does not include a blanket absolute workspace root: captions
are metadata, package identity is a name, and selected weak compiler/linker path
arguments are deliberately excluded from dependency hashes. Matching copied
local traces may therefore be reused even when caches are disabled. Setup files
also contain import, dynamic-library and plugin paths; native link context and
all output families need explicit review. Such a lane must label every copied
artifact as inherited, bind it to a successful origin audit, preserve original
trace bytes rather than rewriting provenance, prove the necessary selected
paths/toolchain/import compatibility, and audit copied plus rebuilt outputs.
It cannot call its copied nonsynthetic traces fresh compilations. This proposal
chooses zero inherited project artifacts so no relocation compatibility claim
is needed.

The source evidence and exact hashes are recorded in
`native-helper-isolation-source-plan-v1.json`. Missing con-agua actual audit
continues to block dependent work before output creation. No actual replay,
resource admission or empirical/proof acceptance is claimed; full port
completion remains false.
