# Helper-target build and evidence worker: scoped design

This is a design only. No worker, coordinator, observer, registry adapter or
auditor is implemented here. No actual path is selected, prerequisite replayed,
prefix inspected, capability observed, registry instantiated or native/proof
command run.
The proposed interfaces below confer no execution or resource approval.
All actual anchors remain null; `full_port_complete=false`.

The companion source-pin record binds the existing coordinator/protocol/runtime,
unchanged Linux runner, stage contract and V2 auditor, pure artifact contract V2,
singleton context resolver, semantic core V2/semantics V3, and source projection.
Their frozen bytes stay unchanged. The older transition design supplies the
state sequence; this document narrows its provisional facet discussion to the
subsequently reviewed selected closure. In particular, KrakenTactics/shared
plugins and deferred IR are not selected by these targets.

## Exact workload and source identities

| # | Workspace / kind | Literal target | Source root |
|---|---|---|---|
| 1 | standalone / library | `ConLecheTests` | `tests/ConLecheTests.lean` |
| 2 | ConAgua / module | `ConAgua.Checker.Prog` | `ConAgua/Checker/Prog.lean` |
| 3 | ConAgua / module | `ConAgua.Checker.ProgTab` | `ConAgua/Checker/ProgTab.lean` |
| 4 | ConAgua / module | `ConAgua.Checker.ProgI` | `ConAgua/Checker/ProgI.lean` |
| 5 | ConAgua / module | `ConAgua.Compiler.Run` | `ConAgua/Compiler/Run.lean` |
| 6 | ConAgua / module | `ConAgua.Compiler.Abi` | `ConAgua/Compiler/Abi.lean` |
| 7 | ConAgua / module | `ConAgua.AsmFile.CrossCheck` | `ConAgua/AsmFile/CrossCheck.lean` |
| 8 | ConAgua / module | `ConAgua.E2E.Check` | `ConAgua/E2E/Check.lean` |
| 9 | ConAgua / module | `ConRon.Dump.Pins` | `vendor/con-ron/ConRon/Dump/Pins.lean` |
| 10 | ConAgua / executable | `romgen` | `ConAgua/Rom/Gen.lean` |
| 11 | ConAgua / executable | `e2e-l` | `ConAgua/E2E/Main.lean` |
| 12 | ConAgua / executable | `e2e-ref` | `ConAgua/E2E/Ref.lean` |
| 13 | ConAgua / executable | `e2e-diff` | `ConAgua/E2E/Diff.lean` |

These are two ordered target lists, not one cross-toolchain invocation. The
standalone library build does not run its shell test battery. Building the four
ELFs does not run them, regenerate checker assembly/pins, or execute fixtures.

Standalone source commit is `e3fd221f1e43826653e210ff725fb2cc3e0d93f0`, selecting
Lean 4.35.0 source commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.
ConAgua is `25e131275d8e9df910c725eb770326f10a25a04e`, Kraken is
`ba12834902fd19e837c97d0e5ea585d41348ee7e`, and their selected nightly source
commit is `c260aee449e6bda694d253413ba713249803b4cb`.
ConAgua's committed vendors remain its own sources. Stage identity `Kraken`
maps explicitly to context/catalog key `kraken`; no observed output chooses it.

The saved source calculation contains 560 standalone module contexts and
442 nightly contexts (425 ConAgua/vendor plus 17 Kraken). All 1,002 projected
headers use the module system. The context ledger labels 270 nightly modules
with an object role; standalone has only IR roles. These are source planning
checks, not observed output counts or an instantiated artifact registry. The
1,002 hypothetical setups, including their 60,737/27,381 importArts entries,
have not been compared with any runtime-emitted setup. The 16/34 nonlocal import
names remain an installation/search-path authentication obligation.

## Prerequisite sequence and immutable history

| Boundary | Required evidence before advancing |
|---|---|
| D | Both completed actual default audits with exact terminal receipts, source/tool identities, warning disposition and current read-only replay; source reviews are insufficient |
| S0 | Actual source-staging receipt and source/Git inventory, independently accepted by the separately pinned V2 stage auditor; all three new trees fresh |
| O | Separately reviewed, guarded observations for both selected installations, tied to S0/default/tool frames; no helper-tree mutation |
| S1 | Standalone cold `build ConLecheTests`, then a new independent phase audit |
| S2 | Identical standalone target with `--no-build --rehash`, then a new independent transition audit |
| S3 | Nightly cold build of targets 2–13 in the table order, then a new independent phase audit |
| S4 | Identical nightly targets with `--no-build --rehash`, then a new independent transition audit |

Each command and expensive audit has its own approved serial slot. The existing
runner alone owns the shared lock. No nested runner, background dispatcher,
automatic retry, cache recovery, package update or resumed partial build is
proposed. Current staging remains incomplete and unauthorized; this sequence
does not bypass its missing ConAgua/default/tool/config/freshness bindings.

Before S1, replay both default chains and the still-current fresh S0 audit.
After S1, S0 is historical: its fresh-tree auditor cannot be rerun unchanged on
a built tree. Later phases need a new historical-chain verifier plus the current
predecessor phase audit, whose complete post-inventory must equal the live
before-state. Thus S3 uses audited S2 with the nightly checkout still fresh.
Both default trees remain current immutable frames throughout. Missing or
changed predecessor sidecars fail before transition validation; the pure V2
missing-before-hash exception cannot repair or weaken an accepted predecessor.

Historical verification must preserve prior raw receipts, plans, control code,
inventories and every replaced metadata buffer under immutable evidence names.
It cannot fabricate old inode/mtime observations from a later tree. Complete
post-artifact preservation and readback are required before an authorized later
rewrite; exact storage/streaming mechanics remain an implementation question.

## Required observations, independent of emitted traces

| Typed observation | Binding and use |
|---|---|
| Detected Lean githash used by Lake `getLeanTrace` | Obtain through the pinned detection path; reject `LEAN_GITHASH` override; require the selected full source commit, not a caption copied from an emitted trace |
| `Lean.versionStringCore` | Preserve the exact primitive string consumed by the trace caption; no distribution-label default |
| `System.Platform.target` | Preserve the actual selected-runtime string and selected Linux/x64 constraints; no inference from host labels |
| `Lean.Internal.hasLLVMBackend()` | Observe one primitive Boolean for each selected installation; all packages within one workspace share it, while the two installations need not agree |
| Selected installation command/configuration values | Bind compiler, linker, archive tool, include/library/search paths and ordered C/link flags used by pinned Lake installation logic; these include untraced material and are not authenticated by depHash alone |

Observation source and exact argv/JSON schema require a separate source review.
It must use only the exact selected Lean/Lake binaries and complete authenticated
installation, from a fresh external private control location. No project source
is compiled for the observation and no project build/cache path is written.
The future observer must retain raw stdout/stderr, its source, input maps,
constructed environment, direct child/runner receipts and full before/after
tool/default/stage frames. Unknown/missing/duplicate fields or a non-Boolean
capability reject the observation; no chosen value may be adjusted to make a
later trace pass. The precise source-owned observation interface is open.

Whole prefix identity includes binaries, headers, libraries, scripts and internal
symlink targets. External loader/system-library dependencies and effective
nonlocal Lean search paths need an explicit authenticated boundary too; a
prefix digest alone does not authenticate everything the OS may load. Existing
native smoke receipts are historical inputs, not current capability observations.
No observation, including a successful native probe, is a compiler-correctness
or ISA-correspondence theorem.

## Planned command and control boundary

S1 uses the selected absolute Lake binary in the accepted new standalone root:
`--no-cache --rehash --verbose build ConLecheTests`. S2 uses the same binary,
root and target with `--no-cache --no-build --rehash build`.
S3/S4 use the new staged `scripts/lake` through the pinned Python with `-I -B`,
the corresponding flags, and the unchanged ordered twelve targets. Concrete
paths, command hashes and environment directories remain unfilled.

The environment must fix `LEAN_NUM_THREADS=1`, `LAKE_COLD=1`,
`LAKE_ARTIFACT_CACHE=false`, `LAKE_RESTORE_ARTIFACTS=false`, and
`CLANG_NO_DEFAULT_CONFIG=1`. `CC` selects a separately frozen wrapper invoking
the selected bundled Clang with `--no-default-config` and its verified header
directory. `LEAN_CC` remains unset under the existing selected source rationale.
All inherited compiler/Lean/Lake/workflow/preload/Git overrides are rejected;
only a constructed allowlist is recorded, never an ambient environment dump.
Installation getter/search-path bindings must close the remaining untraced
command configuration gap before concrete launch review.

Controls, observation source, wrapper, raw logs and per-attempt inventories stay
outside the accepted stage's immutable `control` directory and outside accepted
defaults. A stable private environment belongs to each build/freshness pair.
HOME/XDG/cache directories must be real, private, initially empty and empty with
their original identities at completion. TMP may hold regular temporary files
during its owned command; it must return empty with its original directory
identity. Any allowed retained file belongs in an explicitly named control area,
not a wildcard private cache. Safe real parents, fresh exclusive files, checked
file descriptors and named-path identity prevent symlink/hardlink replacement.

The direct native child remains in the runner's process group. Lean/Clang/Git
descendants may exist during compilation, unlike the fixture-worker rule.
Before reaping, only the identified direct-child zombie may remain besides the
worker; after reaping, require no owned/adopted/escaped visible survivor or
unexpected group member. Exact PID/start/parent/group identity and raw exit or
signal are retained. Sampled `/proc` checks are not complete OS isolation or a
proof against never-observed escape. Nonzero exit, timeout, resource stop and
cleanup failure all block this build; none is an expected fixture outcome.

## Future same-snapshot validation pipeline

1. Retain and hash the exact plan, all Python helper source buffers, source/config
   maps, actual default/stage/predecessor reports and raw receipt metadata before
   parsing or executing them. Load helpers from those same verified buffers.
   Bind exact parent/interpreter/request/argv/input/output/policy/lock identities.
2. Authenticate the full live predecessor against its accepted post-inventory.
   Capture complete file/directory membership and bytes/stat identities for
   staged sources/Git/control, accepted defaults, tools and relevant aliases.
   No `.git` or unrelated-subtree blanket exception is permitted.
3. Recreate the reviewed singleton contexts from the fixed source/config buffers
   and literal target order. Use authenticated stage/cwd/materialization facts
   for actual roots. Validate source/header agreement with core V2. Require the
   exact source closure independently of whatever files the build emits.
4. Only after capability/tool observations exist, a separately reviewed adapter
   may derive the finite expected registry from artifact contract V2. This
   design creates none. Its roles must agree with the context ledger; a backend,
   plugin, deferred-IR, library or target mismatch fails rather than expanding
   acceptance based on observed suffixes.
5. Execute one planned command, preserving exclusive descriptor-bound stdout and
   stderr, raw process/resource evidence and all failure records. After owned
   children stop, capture a complete post-state and raw output buffers against
   it. The worker records raw completion; it does not accept its own artifacts.
6. The independent auditor validates the exact allowed transition plus every
   producer setup/trace/descriptor, warnings and freshness outcome. All source,
   byte ownership, alias and complete-inventory gates are external prerequisites
   to the pure validators, never inferred from their successful return flags.
7. Finish every provenance callback, including actual default and predecessor
   replays, before a filesystem-only terminal closure over all retained files,
   trees and aliases. Return retained validated anchors, not freshly read hashes.

File capture requires regular singly linked project files, safe real ancestry,
matching open-descriptor/path identities and unchanged stat signatures across
the byte read. Inventory includes empty directories and exact membership.
Tool symlinks may resolve only inside their selected authenticated prefix; their
link text, identity, resolution and target bytes are covered together. System
aliases receive their own explicit endpoint bindings. Source/tool/control files
cannot change while late audit callbacks run. The final closure detects
persistent changes across known boundaries; it is not an atomic global snapshot.

Large payloads need a reviewed bounded capture strategy. Full membership/stat/
SHA maps cover every file, while semantic validators receive actual owned bytes
for every source/metadata/artifact leaf they consume. A future facet batch may
read bytes against the same retained post-inventory and retain equal immutable
buffers once, but cannot substitute hashes, lazy expected-value callbacks or
unchecked rereads for the required `bytes` inputs. Every batch and the final
closure must cover the same post-state; complete producer/facet coverage cannot
be traded for lower memory. Peak-memory and archive-size admission remain open.

## Exact setup, trace and output checks

The pure source projection is not the expected runtime JSON at substituted
paths. Re-derive setup values from pinned source/config plus independently
authenticated actual roots/cwd/dependency materialization. Preserve FilePath
dot joins exactly: root source/artifact display paths and dependency realpaths
have different source-defined strings. Never normalize an observed string into
a match or select a context from observed setup/trace data.

Use strict duplicate-key/type-aware JSON. Check all source-selected setup keys,
omitted optionals, primitive options, ordered import arrays and empty plugin/
dynlib lists. Module header `nonModule` capture and typed pure trace captions
use corrected core V2/semantics V3, not rejected semantic V1/V2. Exact serialized
input trees and the independently reconstructed depHash are separate gates.
Hash grouping/order, duplicate Init imports, clear-without-hash-loss nodes,
rendered captions and source-derived options cannot be inferred from a supplied
depHash or trusted trace leaf.

For every required module, check its `.setup.json`, `.trace`, complete descriptors
and owned output bytes. Module-system olean/server/private/ilean/IR/C families
are required by the selected branch; additional `.bc` is controlled only by the
authenticated capability. Native objects use the source-selected exported C
object facet even for the Linux no-export linkInfo alias. Independently check
each required object trace and four executable traces, with root-first ordered
object dependencies and exact output-content hashes. No `.c.o.noexport`, `.bc.o`,
shared/plugin, deferred or archive family is accepted for this selected branch.

The artifact contract supplies path/sidecar/descriptor/transition rules but
explicitly returns setup/depHash/warning authority false. Semantics V3 supplies
conditional setup, ordered trace and byte-descriptor matching, but not inventory,
producer, resource or warning authority. The new auditor must combine both
without discarding either limitation. Check every producer in the finite graph;
checking only explicit roots or accepting imported output hashes in isolation
does not establish the helper build's complete provenance.

Only recognized artifacts may have their one source-defined hash sidecar.
Unknown files, extra packages, nested suffixes, `.nobuild`, restoration archives,
`.lake/config` for these TOML packages, or temporary leftovers fail acceptance.
ConAgua may retain only the reviewed zero-byte script lock and exact private
warning-store entries named/content-bound by nonsynthetic local traces. The
empty lock is handled by the transition contract, not passed as a nonempty
compiler artifact to semantics V3. The warnings wrapper covers only its selected
namespaces; the auditor must inspect all standalone, vendor, ConRon and Kraken
trace logs plus raw logs. Errors/admissions fail; other warnings need an explicit
independent disposition before advancing. No fallback warning elaboration runs.

Freshness is its own S1→S2 or S3→S4 transition. Compiled/setup/trace/warning bytes
and identities remain unchanged. Only exactly permitted sidecar mtime/ctime and
the existing empty script-lock metadata can change. An accepted predecessor's
sidecar cannot disappear; no silent rebuild, refreshed trace or restored output
is a freshness success. Allowed ancestor directory metadata changes are derived
from actual permitted children, not excused for all source/Git directories.

## Proposed resource envelopes, not approved commands

| Future job | Proposed RSS cap / timeout | Rationale and remaining check |
|---|---|---|
| One selected-installation observation | 2 GiB / 300 s | Small source-owned getter program, streaming tool verification; exact probe implementation and empirical fit untested |
| S1 or S3 helper build | 16 GiB / 43,200 s | Retains the existing follow-on coordinator's 12-hour/16-GiB build proposal; Lean pool one, potentially expensive source elaboration plus legitimate compiler descendants |
| S2 or S4 freshness | 8 GiB / 7,200 s | No compilation permitted, but complete rehashing/metadata work; unmeasured proposal, must not fall back to rebuilding |
| One independent phase audit | 8 GiB / 7,200 s | Full source/tool/default/producer verification; requires bounded same-inventory payload handling and measured size admission |

Every envelope uses seven GiB reserve, unchanged 0.1-second group sampling,
headroom admission `RSS cap + reserve`, the same shared serial lock and no
`RLIMIT_AS`. These are proposals, not observed needs or hard cgroup reservations.
They cannot inherit approval from the separate 2-GiB/30-minute staging proposal. Final plan review
must account for observation/audit output sizes, exact default replay costs,
current memory/disk headroom and retained evidence capacity. Resource failure
preserves the attempt and requires separate review; no automatic cap increase,
cache-credit admission or deletion of accepted evidence is proposed.

## Open decisions before implementation or launch

1. Specify and source-review the exact getter program/API/serialization and
   installation search/configuration observation, including external loader
   dependencies and the 16/34 nonlocal import resolution boundary.
2. Specify the concrete actual-root/cwd/materialization adapter and expected
   display strings from retained plan/source facts. No observed-output matching
   or generic path-normalization fallback is allowed.
3. Define the historical predecessor verifier after authorized metadata changes;
   fresh S0 replay is not valid after S1. Preserve complete chain/bytes and bind
   the new phase auditor independently of all old source/audit versions.
4. Review the registry/context/semantic bridge for both capability branches and
   every selected producer facet. Do not instantiate an actual registry now.
5. Define bounded byte retention, immutable evidence archives and disk admission
   without weakening full snapshot/facet coverage or inventing historical stats.
6. Define exact child/process evidence and untraced compiler/linker configuration
   bindings. Top-level argv and verbose text do not prove observation of every
   short-lived descendant command, and sampled cleanup is not OS isolation.
7. Implement separately named worker/coordinator/auditor schemas and adversarial
   pure fixtures for wrong tool/context/capability, missing predecessor, changed
   bytes/aliases, late mutation, warning errors and incomplete cleanup. None is
   implemented or source-cleared by this design.
8. Bind both actual defaults, completed V2 source stage, observations, fresh
   controls and exact resource plan; obtain root's concrete execution review.

S4 would be a helper-build integrity checkpoint only. Later generation needs
separate transitions at the same built paths before any final helper freeze.
No fixture outcome, assembly regeneration, compiler refinement, ABI/encoding/
ISA/loader theorem, actual x64 execution correspondence or final port audit is
accepted by this design or by the earlier pure 1,002-setup projection.

## Source-pin interpretation

`native-helper-build-worker-design-v1.json` records exact repository-file pins,
the thirteen previously captured target-source identities, selected source
commits and the source-index chain for Lake/Lean definitions. This preparation
hashes only repository sources and saved metadata. It does not reopen the
installed distributions, accepted default outputs, staged external sources or
actual receipt paths embedded in those records. External source identities are
inherited recorded evidence, not new current observations. The source setup
projection and context counts are cited as historical pure calculations; neither
is rerun here. The freeze contains this document and its companion record only.
