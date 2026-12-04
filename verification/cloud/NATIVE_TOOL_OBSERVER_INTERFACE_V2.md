# Selected Lean/Lake observation interface V2 — design only

No observer, worker, auditor or executable probe is implemented by this packet.
No tool binary, project build, default audit, capability probe, registry or
lock was run. V2 reuses the 54 repository source snapshots and saved inventory metadata
from V1; no installed source or tool prefix was reread. All actual
observations, paths, receipt anchors, resource approvals and acceptance remain
unresolved. Frozen helper-build and staging packets are unchanged.

The prerequisite D still requires **both successful actual default audits**.
Root reported that ConAgua's build and freshness commands exited zero but its
frozen worker rejected two existing vendor `ConLeche/Challenge.lean` declarations
using `sorry` (lines 123 and 132). This packet neither rereads that attempt nor
accepts those declarations. The observation sequence cannot run under the helper
workflow until D and an actual independent V2 staging audit succeed. Source
inspection and successful command exits cannot replace that gate. The separate
investigation of a fresh explicit-target workflow does not waive D or authorize
this observer workflow.

## V2 correction and preserved V1 evidence

V1 was rejected because its closed common Environment list omitted four names
that its own A Env.vars assignment list included. V2 preserves the frozen V1
packet, independent rejection and root disposition. It adds exactly
`LAKE_CACHE_KEY`, `LAKE_CACHE_ARTIFACT_ENDPOINT`,
`LAKE_CACHE_REVISION_ENDPOINT` and `LAKE_CACHE_SERVICE` to the fixed observed
list in both lanes, immediately after `LAKE_NO_CACHE`. The common list now has
40 distinct names and covers all 24 selected Linux Env.vars assignment names.
The raw schema is versioned to `selected_tool_observation_raw_v2`; a V1 record
cannot be accepted as a V2 report. Existing field types, limits, name-list
ordering, flags, ACK rules, provider boundaries and prerequisites remain.

The author was V1's independent reviewer and is now the V2 author. A different
independent review and root disposition are required; this packet claims no
independent clearance of itself.

## Selected sources and what they establish

The two selected releases retain source commits
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc` (4.35.0) and
`c260aee449e6bda694d253413ba713249803b4cb` (nightly 2026-10-20).
`source-acquisition.json` records all 54 exact source-file hashes, original
paths, repository snapshots and their saved distribution-inventory keys. No
prefix-wide scan or binary read was used to obtain them.

The following definitions are present in both versions; the companion index
binds each version's bytes independently.

| Source | Relevant definitions and consequence |
|---|---|
| `Init/Meta/Defs.lean` | `Lean.githash`, version component getters, `versionStringCore`, `Internal.isStage0`, `Internal.hasLLVMBackend`. Values originate in runtime externs; filenames do not establish them. |
| `Init/System/Platform.lean` | `getTarget`, `target`, OS predicates. A selected Linux archive is not an observation of the returned string or Boolean. |
| `Lean/Compiler/FFI.lean` | `getCFlags'`, `getInternalCFlags`, both linker flag families. Space splitting, empty-token removal and `ROOT` replacement are defined here; the underlying flag strings are opaque externs. |
| `Lake/Config/InstallPath.lean` | `findInstall?`, joint-home detection and `LeanInstall.get`. In the selected collocated branch githash is `Lean.githash`; bundled `clang`/`llvm-ar` are selected only when their paths exist and overriding variables are absent. |
| `Lake/Config/Env.lean` | `Env.compute`, `leanGithash`, `vars`, initial and augmented paths. `LEAN_GITHASH` can replace the detected hash; this must be rejected at the outer boundary. |
| `Lake/CLI/Main.lean` | `CliM.run`, `mkLoadConfig`, `lake.env`. With an explicitly absent configuration, `env` forwards `config.lakeEnv.vars` and does not call `loadWorkspace`. |
| `Lake/Load/Config.lean`, `Load/Package.lean` | Configuration path construction and `configFileExists`; an explicit `.toml` suffix takes a direct existence test, without implicit `.lean` fallback. |
| `Lake/Build/Run.lean` | `mkBuildContext` hashes `lakeEnv.leanGithash` and uses `Lean.versionStringCore` in the caption. Observing one does not substitute for the other. |
| `Lean/Util/Path.lean`, `Lean/Environment.lean` | Actual ordered search-path resolution, root-directory precedence, and module/IR part loading. A resolved main `.olean` does not authenticate all transitively loaded bytes. |
| `Lake/Config/Workspace.lean` | Build-workspace paths prepend package directories. An observer without a project does not observe those later augmented workspace paths. |

These sources establish the algorithms and the conditional relationship to
later builds. They do not prove source-to-binary correspondence for the tools,
the loaded native symbol providers, the current filesystem, or the getters'
runtime values. Pinned release provenance is an operational trust boundary,
separate from the requested compiler/ABI/ISA proof chain.

## Two complementary lanes, one installation at a time

Let `P` be the separately authenticated selected installation, and `C` a fresh
private observer-control root, both still unbound. `C` is outside all helper,
default, tool and old evidence trees. Each installation has its own `C`; neither
installation may supply facts for the other. The root is reused unchanged only
between its two lanes. There is no project or Lake configuration in `C`.

The future packet will contain four separately hashed, standalone source files:
direct-getter and Lake-child-getter variants for each of the two fixed source
name lists. They must contain only the source recipe below, fixed field names,
and the selected list of 16 or 34 nonlocal names from the frozen projection.
No source file or command-line argument supplies expected getter values. There
is no locally imported helper module requiring a generated `.olean`.

| Lane | Exact argv template, each element separate |
|---|---|
| A: direct selected-runtime/installation getter | `[P/bin/lean, --run, C/ProbeDirect.lean]` |
| B: actual Lake environment bridge | `[P/bin/lake, --dir, C, --file, C/absent-observer.toml, --no-cache, env, P/bin/lean, --run, C/ProbeLakeChild.lean]` |

Both run with current directory exactly `C`. The file
`C/absent-observer.toml` must be absent before and after, with safe real parents;
its explicit extension prevents configuration-language fallback. No `lakefile`,
manifest, toolchain, `.lake`, generated Lean output or configuration cache is
permitted. This absence and the source-defined branch are independently checked,
not accepted from the child's output. No `-o`, `-i`, `-c`, plugin, dynlib, setup,
workspace or project build argument is passed. The future implementation must
still review exact Lean CLI output behavior and fail if any unexpected file is
created; this design does not assert that an unrun `--run` command succeeded.

Each lane has its own unchanged `linux_job` receipt and serial slot. Lane B's
direct native child is Lake; the expected selected Lean is its one observed
child. A is not nested within B, and neither wraps another `linux_job`.

## Normative source/API recipes, not executable implementations

Both source variants use public definitions from `Init.Meta.Defs`,
`Init.System.Platform`, `Lean.Compiler.FFI`, `Lean.Util.Path`,
`Lean.Data.Json.Printer` and `Lake.Config.Env`. The future exact source imports
and elaboration must be separately reviewed and tested; no generated source or
successful compilation is supplied by this design.

Both variants:

1. Require `main` to receive an empty argument list. Read `IO.appPath` and
   `IO.currentDir`, `Lean.searchPathRef.get`, and the fixed allowed environment
   names. Do not enumerate or dump the process environment.
2. Evaluate `Lean.githash`, `Lean.version.major/minor/patch`,
   `Lean.versionStringCore`, `Lean.version.isRelease`, `Lean.version.specialDesc`,
   `Lean.Internal.isStage0 ()`, `Lean.Internal.hasLLVMBackend ()`,
   `System.Platform.target`, `isLinux`, `isWindows`, `isOSX` and `isEmscripten`.
   Store their primitive results without converting Booleans to text.
3. For each fixed nonlocal name in exact list order, call
   `Lean.searchPathRef.get`'s `SearchPath.findWithExt "olean"` and
   `findModuleWithExt "olean"`. Return each optional result separately. If a
   main path exists, return existence observations for that main path and its
   source-defined `.olean.server`, `.olean.private`, `.ir.sig` and `.ir`
   companions. These are resolution/existence observations, not file hashes or
   evidence of actual importing. Do not import those queried modules to test
   them, traverse directories or select a different name list from results.
4. Construct a single `Lean.Json` object with literal unique keys; use primitive
   `Json.str`, `Json.bool`, `Json.num`, `Json.null`, ordered `Json.arr` and
   `Json.mkObj`, then `Json.compress`. Write exactly that UTF-8 object plus one
   LF to the owned stdout stream and flush. No explanatory text is printed.
5. After flushing, block on one stdin line. Only literal `ACK\n` permits exit
   zero; EOF or another line fails. The supervisor sends those four bytes only
   after retaining the raw report and process/map checkpoints. This protocol
   creates a reviewable observation point; it does not establish atomic loader
   state or prevent every never-observed transient event.

Lane A additionally calls `Lake.findLakeLeanJointHome?`, then
`Lake.findInstall?`. It requires the collocated shape with no Elan installation,
and preserves the returned Lean/Lake installation records. It calls
`Lake.Env.compute lake lean none (some true)` using the same constructed outer
environment as B. It returns the exact `Env.vars` assignments and the path
projections named in the schema. It also returns the public FFI arrays for the
detected sysroot, preserving array order and empty strings where the API does.
The independent auditor checks all installation-field and FFI relationships;
the getter does not manufacture expected paths or normalize returned values.

Lane B does **not** recompute `Env.compute` under the forwarded environment:
doing so would prepend directories again and observe a different environment.
It returns only the common runtime/resolution record and fixed forwarded
variables. The supervisor/auditor compares those variables to the retained A
`Env.vars` plus unchanged inherited allowlist using exact unset-versus-set
semantics. In particular, B's `LEAN_GITHASH` is generated by actual Lake and
must equal A's `env.leanGithash`, both runtime getter hashes and the selected
full source commit. A preexisting outer override is never permitted.

B observes actual Lake's environment projection; its child still runs the Lean
runtime. Thus B alone does **not** directly observe Lake's own capability,
version-caption or target getters. Applying those child values to Lake requires
the separately authenticated common runtime/native-provider boundary below.
If that cannot be established, the Lake capability/ToolFacts bridge stays
unresolved, even if A and B print identical values.

## Closed raw schema and value gates

The companion JSON supplies the literal field sets and type grammar. There is
no generic extensible metadata dictionary and no `success`, `verified`, expected
hash, registry, source context, prerequisite or acceptance flag in child output.
The outer report, which is separately authenticated, owns all those decisions.

Installation and dynamic-library records require explicit field-by-field JSON,
including each library's `plugin` and `runtimeOnlyDeps`. The pinned generic
`ToJson Dynlib` instance serializes only its path and is insufficient here.

`schema` is literal `selected_tool_observation_raw_v2`; `lane` is one of the
two fixed literals selected by the separately pinned source file, not by output
inspection. Every optional value is explicit JSON null or its stated primitive
type; no omitted keys. JSON numbers occur only as bounded nonnegative integer
version components, never a Boolean or float. Parser limits are one MiB raw
stdout, depth 16, 4,096 elements per array, 16,384 UTF-8 bytes per string and
version components at most 2^31-1. These are fail-closed design limits, not claims
that an unobserved release fits them. No duplicate keys, nonfinite values,
surrogates, BOM, extra JSON document, extra line, stderr byte or trailing data is
accepted. Preserve raw bytes even when parsing fails.

The main gate requires stage0 false, Linux true, the other three OS predicates
false, a nonempty source-compatible x86_64 Linux target, a primitive capability
Boolean, and githash equal to the exact selected source pin. The exact version
string is checked against the three returned integer components and the frozen
ToolFacts grammar; no version or backend value is copied from an archive name.

All printed paths are compared literally to source-derived expected strings
under independently authenticated roots. Canonical path/alias identity is a
separate filesystem gate. No normalization of an emitted string, matching by
basename, order-insensitive flag comparison, or dropping a duplicate search-path
entry is permitted. A normally starts with only the selected builtin Lean
library path; B adds the exact Lake-forwarded path before that builtin path.
The relevant Lean startup branch must be independently bound before this becomes
a concrete expected vector rather than a source-derived design condition.

## Source-derived constraints for the four added observations

The selected **outer environment policy**, still not an actual constructed
map, explicitly requires all four names to be absent in both A and B's outer
processes. Reject inherited presence by name before launching either lane,
including an empty or whitespace-only value; do not copy or print the rejected
value. The future independently authenticated complete outer map must prove
this absence. An omitted observation field is never evidence of absence.

Both retained `Lake/Config/Env.lean` versions have the following exact branches:

| Name | Env.compute source expression | Env.baseVars source expression |
|---|---|---|
| `LAKE_CACHE_KEY` | `(IO.getEnv name).map (·.trimAscii.copy)` | `env.cacheKey?` |
| `LAKE_CACHE_ARTIFACT_ENDPOINT` | `(IO.getEnv name).map normalizeUrl` | `env.cacheArtifactEndpoint?` |
| `LAKE_CACHE_REVISION_ENDPOINT` | `(IO.getEnv name).map normalizeUrl` | `env.cacheRevisionEndpoint?` |
| `LAKE_CACHE_SERVICE` | `(IO.getEnv name).map (.ofString ·.trimAscii.copy)` | `env.cacheService?.map (·.toString)` |

The bindings are at compute lines 180–183 and baseVars lines 297–300 in each
retained version. `normalizeUrl` at lines 215–216 removes one trailing `/` when
present. These are descriptions of selected source expressions, not permitted
input transformations at the outer boundary. The selected policy admits no
set input for any of these names, so it never invokes a value-transform branch
for an admitted input. In particular, a set empty string is not None; trimming
or URL normalization does not convert a present Option value into absence.
No cache service parsing/toString result for a set input is assumed here.

With an independently established absent outer input, IO.getEnv yields None;
Option.map preserves None, giving each cache field None. The cache-directory
updates do not change those fields. baseVars emits a literal assignment pair
for every name with None as its value, and vars keeps those ordered pairs. The
pinned `IO.Process.SpawnArgs.env` contract states that None removes a child
environment entry and Some sets it, in left-to-right order. Together with the
existing config-free Lake env source branch, this derives expected absence in
B's selected child. It remains conditional on the actual runtime/provider and
CLI/source binding gates; source reasoning alone is not a runtime observation.

For each added name, the future auditor must require **all** of:

1. Independently authenticated absence from the constructed outer map, with
   inherited presence refused before launch.
2. The exact explicit pair `[name, null]` in A's 40-name Environment report.
3. The exact explicit pair `[name, null]` in A's 24-name EnvProjection.assignments.
4. The exact explicit pair `[name, null]` in B's 40-name Environment report,
   compared with the independently derived assignment map and inherited map.

Missing, duplicated, reordered or extra names fail the closed array grammar.
Any reported string, including `""`, `" "` or `"null"`, fails these selected-value
constraints. It must not be normalized or coerced to JSON null. Observed null
also cannot replace the independent outer-map check. This closes V1's omitted
field ambiguity in the design; it does not implement or test an actual parser,
probe, environment constructor or auditor.

## Constructed environment and native configuration

The outer environment rejects inherited Lean/Lake/Elan, dynamic-loader, compiler,
Git and workflow overrides before constructing a fixed allowlist. It records
only allowlisted values. `LEAN_GITHASH`, `LEAN_SYSROOT`, `LEAN`, `LEAN_PATH`,
`LEAN_SRC_PATH`, `LEAN_AR`, `LEAN_CC`, `LAKE_HOME`, `LAKE_OVERRIDE_LEAN`,
`ELAN_HOME`, `ELAN_TOOLCHAIN`, `LD_PRELOAD`, `LD_LIBRARY_PATH`, `LD_AUDIT`,
`LD_DEBUG` and their control-affecting alternatives are absent in A/B's outer
environment. Controlled Lake-derived child values in B are a distinct,
source-derived set and must not be mistaken for authorized ambient overrides.

The allowlist fixes private HOME/XDG/TMP paths, locale/timezone, selected PATH,
`LEAN_NUM_THREADS=1`, `LAKE_ARTIFACT_CACHE=false`,
`LAKE_RESTORE_ARTIFACTS=false`, `LAKE_COLD=1` and
`CLANG_NO_DEFAULT_CONFIG=1`; any CC wrapper is the already frozen selected
wrapper. The complete concrete map is still null and must be reviewed alongside
the future build map. `Env.compute` is an observation of configuration; it is not
a compiler invocation. Public FFI flags and the complete `LeanInstall` arrays
must be preserved exactly, including flags not hashed into Lake depHash.

Expected selected branch: existing bundled `clang` and `llvm-ar`,
`customCc=false`, and `leanCc?=none`. The CC wrapper does not override this branch
while bundled clang exists; it covers callers that invoke `cc` themselves.
No missing tool may silently fall back to PATH. `ccFlags`,
`ccLinkStaticFlags` and `ccLinkSharedFlags` must equal the source-defined ordered
concatenations of public FFI arrays. Flags that name files, plugins, response
files, sysroots, linkers or search directories require independent endpoint and
byte authentication; a flag's presence in a report does not authorize it.

## Loader and nonlocal-import boundary

Before either lane, a separately reviewed auditor must bind the actual selected
Lean/Lake executables, all underlying installation bytes and internal aliases,
the ELF interpreter and external system-library/search/configuration inputs.
At each flushed-report checkpoint, retain the exact identified process tree,
raw mappings and loaded file identities before acknowledging the child. For B
that includes both Lake and Lean. Preserve inode/device/path/alias relationships
and raw maps; deleted, unknown, writable-replaced or outside-unapproved providers
fail. Whole prefix authentication remains necessary; queried main OLeans alone
are insufficient.

The loader evidence interface must include owned ELF bytes and parsed
PT_INTERP, DT_NEEDED, RPATH/RUNPATH and relevant symbol/version/relocation
records, loader cache/configuration bytes where consulted, and the raw mapping
checkpoints. In particular, the selected providers for the `lean_get_githash`,
`lean_version_get_*`, `lean_system_platform_*`,
`lean_internal_has_llvm_backend` and compiler-flag extern families must be
explained for both processes. A generic `loader_ok` flag, `ldd` text, assumed
system path, matching filename or list of mapped libraries cannot establish
symbol-provider equivalence. Exact source-owned loader/provider reconstruction
or an independently reviewed bounded observation method is an **open gate**;
none is implemented or established here. Static and sampled evidence are not a
formal ELF/loader theorem or complete monitoring of every transient load.

For nonlocal names, independently derive the same ordered search roots and
`findWithExt` root-precedence rules from retained sources. Require exact name
coverage/order, a real existing returned main path, and the complete selected
prefix identity for all companion and transitive installed artifacts. A root
directory match followed by a missing deeper OLean fails; the API does not retry
later roots in that case. The full future helper inventory must also exclude
shadowing `Init`, `Lean` and `Std` roots in earlier workspace build directories.
Those later workspace paths are source-derived from authenticated actual
roots/configuration, **not observed by the project-free probe**. Explicit local
`importArts` paths remain subject to the existing whole producer/setup audit.

This observation does not enumerate all modules actually imported by the build,
validate their theorem assumptions, or prove all artifact bytes were used by a
native compiler. That distinction survives every successful observation.

## Evidence, cleanup and acceptance handoff

Retain exact source/plan/schema buffers, constructed outer/derived child maps,
selected tool/default/stage/predecessor anchors, full pre/post inventories,
stdout/stderr and ACK bytes, canonical runner request/receipt, raw resource
samples, direct and descendant identities, exit/signal and all map checkpoints.
Before parsing use the same retained bytes whose hashes are anchored. The ACK
step is transport sequencing, not approval of the reported values.

The runner starts its worker in a new session: worker PGID equals worker PID and
differs from runner PGID. Native children inherit the **worker** group. A expects
one direct Lean; B expects direct Lake plus its explicitly observed selected
Lean. Both identities include start ticks and parent relations. Before direct
reap, permit only its identified zombie sentinel; afterward reject observed
survivors, adopted/escaped descendants or unknown group members. Sampling is
not complete process isolation. Resource stop, timeout, cleanup error, malformed
output or any nonzero exit fails the observation; no expected timeout is allowed.

Private control files are exclusive regular singly linked files under safe real
ancestors. HOME/XDG/cache remain empty with original identities; TMP returns
empty. No tool/default/helper/source/Git/control input may change. Finish all
prerequisite and provenance callbacks before the terminal filesystem-only full
identity/membership/alias closure, and return retained validated anchors. This
detects persistent mutations across those boundaries, not an atomic snapshot.

Only a separately reviewed actual auditor could convert the two accepted raw
lanes into ToolFacts and one capability Boolean for the selected installation;
every package in that workspace must use that one Boolean. It must first close
the common-native-provider and future workspace nonlocal-resolution gates.
No observed trace, setup or artifact chooses any value. Resource needs remain
unmeasured; the previous 2-GiB/300-second observation proposal is not approval
and may need a separately reviewed allowance for two processes and complete
evidence capture. No broader helper-worker implementation is authorized here.

Current unresolved items are exact future probe-source elaboration and Lean
CLI/import startup binding, a source-reviewed loader/provider checker, concrete
private paths and environment, complete stage/default acceptance, actual
observations, and resource/launch review. All remain explicit null anchors in
the companion record. `full_port_complete=false`.
