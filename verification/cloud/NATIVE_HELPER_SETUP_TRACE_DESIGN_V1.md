# Selected helper setup and dependency-trace contract

This is a source-derived design, not an implemented validator or an actual
build audit. It extends the scope proposed by the frozen artifact contract V2;
it changes no V1/V2 bytes. All actual default/stage/predecessor/capability
anchors and resource approvals remain null. `full_port_complete=false`.

The companion `native-helper-setup-trace-source-anchors-v1.json` pins the exact
installed source files used below, for Lean 4.35.0 commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc` and nightly commit
`c260aee449e6bda694d253413ba713249803b4cb`. Lake paths below are relative to
`src/lean/lake/Lake`; Lean paths are relative to `src/lean`. Line references
use nightly unless a stable line is also given.

## Finite inputs and interfaces

The proposed pure interfaces accept owned bytes and typed facts, never an
`expected_depHash`, hash callback, provenance callback, arbitrary trace leaf,
or a caller-supplied setup object as authority.

| Interface | Exact input and output obligation |
|---|---|
| `derive_contexts(frozen_sources, fixed_targets)` | Parse the three pinned TOMLs/manifests and exact Lean fast-import headers; resolve package/library/executable contexts, selected config defaults, import flags and request ordering. Return a finite context graph or an explicit unresolved-context error. |
| `derive_setup(context, graph, rooted_paths, capability)` | Return the exact typed JSON value produced by `mkModuleSetup`; reject unsupported options/backend/config branches, missing path bindings or unresolved contexts. No observed setup content is used to construct this expectation. |
| `derive_trace(facet_key, graph, artifact_bytes, typed_install_facts)` | Recursively construct one source-defined `Trace` tree for this finite facet family, calculating all leaves from selected bytes/config values. Return root UInt64 hash plus exact serialized inputs. No arbitrary hash leaf is accepted. |
| `check_setup_trace(facet_key, raw_setup, raw_trace, derived)` | Parse strictly, reject duplicate JSON keys and unknown/missing keys, compare semantic setup JSON, exact trace-input arrays and root `depHash`; retain V2 output-descriptor and payload/hash checks. Trace log classification remains a separate acceptance gate. |

`frozen_sources` means the complete pinned source/config maps, not only files
reachable from selected targets. `artifact_bytes` is a complete finite
path-to-owned-bytes map with the same inventory identities as the selected
phase. Derived artifacts must have their producer setup/trace checked in
dependency order; no self-authenticating `.hash` or `.trace` is a leaf authority.
Installed compiler/library bytes belong to the separately authenticated whole
tool prefix. New stage roots and output paths must be bound externally before
any concrete call; this design supplies none.

The old-stage and accepted-default inventories remain unchanged. The separate
`NATIVE_HELPER_V2_PREDECESSOR_CLARIFICATION_V1.md` is mandatory: live before-state
equals the accepted predecessor post-inventory, including sidecars. A pure
missing-before-sidecar case cannot excuse deleting an accepted S1 output.

## Header, context and option derivation

Use the semantics of `Lean/Elab/ParseImportsFast.lean:150–165,217–244` rather
than a generic regex: retain `module`, `prelude`, and every ordered import's
`isExported`, `isMeta` and `importAll` flags. Without `prelude`, the parser adds
ordinary `Init` and then meta `Init`. Preserve both occurrences.
Both injected Import records have `isExported=true`, including in a module;
an explicit unqualified module import instead defaults to false.
Lake's local module dependency discovery deduplicates in first-occurrence order; its import
trace fold does not. A reachability set from the V2 path registry cannot
replace this ordered graph.

Imports resolve through workspace package order and reverse library order
(`Config/Workspace.lean:279–284`, `Config/Module.lean:42–60`). No local provider
means Lake leaves that import out of `ModuleImportInfo` (`Build/Module:442–470`),
as for installed `Init`/`Lean` modules; do not invent per-file Lake trace leaves
for these. Their actual resolution still requires the fixed search paths and
complete selected tool-tree identity. Multiple local providers require the
source-defined disambiguation check, not choosing the first convenient one.

Executable roots use `LeanExe.toLeanLibConfig`, not automatically the named
library configuration (`Config/LeanExe:29–51`). Target lookup prefers an
executable root while import lookup uses named libraries. The memoized key
contains package/module/facet but not library context (`Build/Info:40–51`,
`Build/Index:40–49`, `Build/Key:129`, `Build/Infos`). `CLI/Build:54–55` fetches
targets in argument order; recursive fetches can claim a module first.
Therefore context identity must include the source-derived first-request
context or prove that every colliding context is equivalent for all relevant
fields. In particular `allowNonModules` can differ. This design does not
assume equivalence or accept a context copied from observed setup JSON.
An alternative is a closed finite set of source-admissible per-facet contexts,
derived before observed traces are supplied, with a checked global consistency
condition for shared memoized jobs. A raw set of contexts seen in outputs is
not such a derivation. Captions do not enter `BuildTrace.mix` hashing, so
different extra-dependency captions can leave depHash unchanged; differences
in input order or dependency values can change the hash. Exact serialized
input checking must cover both kinds rather than equating equal root hashes
with equal contexts. Neither the exact ledger nor that finite alternative is
implemented or completed here.

Effective options are the ordered override merge:
`buildType.leanOptions ++ package.leanOptions ++ library.leanOptions ++ overrides`
(`Config/LeanLib:208–219`, `Build/Module:675–677`). Proposed selected execution
rejects extra per-package overrides, so the last map is empty. Release build
options and `leanArgs` are empty unless the pinned config adds them.
Standalone ConLeche adds no options; ConAgua/Kraken set `autoImplicit=false`
and `relaxedAutoImplicit=false`; vendored ConLeche and ConRon libraries set
both true. No defaults are silently inserted into the JSON options map.
Options serialize as the exact primitive Bool/Nat/String values supported by
`Lean/Util/LeanOptions.lean`, with its CLI formatting for trace captions.

## Exact setup JSON

`Build/Module:719–731` (stable `:660–672`) constructs:

```text
{ name: moduleNameString,
  package: originalPackageNameString,
  isModule: parsedHeader.isModule,
  importArts: computedNameToNestedPathArrays,
  dynlibs: orderedPathStrings,
  plugins: orderedObjectsOfShape({path: pathString}),
  options: effectiveTypedOptionObject }
```

The selected packages are not bootstrap packages, so `package` is present
(`Config/Package:160–161`). `imports?=none` means the `imports` key is omitted,
not JSON null. Each plugin is an object, not a bare path; absent `initFn?`
means no `initFn` key. These shapes follow `Lean/Setup.lean:69–80,145–165,188–213`
and deriving JSON `Lean/Elab/Deriving/FromToJson.lean:29–41`. JSON object-key
order is not semantic; array order and primitive types are exact.

For a module-system import, ordinary artifact paths are
`[[olean, olean.server], [ir.sig, ir]]`; all-import paths additionally include
`olean.private` in the first array. A legacy import has `[[olean]]`. Direct
imports never demote an earlier all-import. The transitive setup walk
(`Build/Module:258–317`, stable `:246–305`) uses two independent visited sets,
`allVisited` and `metaVisited`: a prior all-import does not consume a later
meta traversal. Follow its stack order and flags exactly; do not substitute
ordinary transitive graph closure. Paths are source-derived selected-root
paths, not accepted simply because they exist.

Import libraries come from `fetchImportLibs` (`Build/Module:156–192`):
same-library precompiled imports contribute individual module plugins;
foreign precompiled imports contribute whole shared libraries, deduplicated by
library name in encounter order. `mkLoadOrder` (`:203–223`) traverses both
ordinary and runtime-only dependencies before each library. `computeModuleDeps`
(`:231–255`) begins with external+explicit dynlibs and explicit plugins, then
partitions ordered imports by `plugin`. On Linux, if either result is nonempty,
it inserts the selected installed Lake shared plugin at plugin index zero.
This insertion occurs after `libTrace` capture: the eager Lake plugin is bound
by setup/tool identity but has no additional invented dependency-hash leaf.

## Trace algebra and hash leaves

Write `N(c)` for `BuildTrace.nil` (hash 1723, no inputs, mtime zero), and
`A ⊕ B` for `BuildTrace.mix`: retain A's caption, append B as one child,
`hash=mix64(A.hash,B.hash)`, `mtime=max(A.mtime,B.mtime)`. Parentheses and empty
groups matter. This operation is not associative. `withoutInputs` clears
children but preserves the already derived hash. See `Build/Trace:320–369`.

Use the preserved exact runtime hash sources, not a host hash implementation:
`evidence/lean-runtime-hash-sources-v1/manifest.json`. `Hash.nil=1723`;
`mix64(h,k)` performs UInt64 wrapping with `M=0xc6a4a7935bd1e995`,
`k*=M; k^=k>>47; k^=M; return (h^k)*M`. The XOR before the final multiplication
is intentional. Binary file hash is `mix64(1723, runtimeHash(bytes, seed=11))`;
text input first replaces CRLF by LF. Runtime string hashing excludes only the
terminating NUL, not embedded NUL. UTF-8 bytes and x86_64 little-endian word
loads are explicit assumptions of the selected platform profile.

`Pure(x)` is a leaf with `pureHash(x)`, not a raw runtime hash. Bool uses
`mix64(1723, 11 if true else 13)`; Name uses its source-defined cached hash;
Option String uses its source-defined tagged `Hashable` hash then the outer
mix. The specialized `ComputeHash(Array)` folds from 1723 over element
`pureHash` values (including empty arrays), without another outer mix
(`Build/Trace:222,256–259`; `Init/Data/Hashable.lean`). Do not use the raw
Hashable Array seed 7. Source evidence for instance selection is also pinned.
More explicitly, raw Name hash is 1723 for anonymous,
`mix64(hash(prefix),runtimeHash(utf8(component),11))` for a string component,
and `mix64(hash(prefix),n if n<2^64 else 17)` for a numeral component; its
pure hash is `mix64(1723,rawNameHash)`. Pure String is
`mix64(1723,runtimeHash(utf8(s),11))`; Pure Option String is
`mix64(1723,11)` for none, and
`mix64(1723,mix64(runtimeHash(utf8(s),11),13))` for some s.

`F(path)` is the exact `Artifact.trace` (content hash, artifact-name caption,
no children, effective Artifact-record mtime). That mtime is not necessarily
`stat(path).mtime`: module artifact records are assigned the module trace-file
mtime (stable `Build/Module:1023,1130–1137`; nightly `:1117–1124,1146`), and
native builders also update returned Artifact records. Preserve source-defined
record/trace assignment order for any later mtime reasoning; serialized hashes
and inputs do not encode mtimes. `L` is the leaf hashing the detected Lean githash
string, with the source-derived version/commit caption (`Build/Run:366`);
it is not the binary or distribution digest. Reject inherited `LEAN_GITHASH`.
`P` is the leaf hashing `System.Platform.target` with that target as caption.
Do not guess either runtime value from an archive filename.

Metadata comparison constructs the entire expected tree first.
`serializeInputs` (`Build/Common:129–145`) emits `[caption,hash]` for a child
without children, otherwise `[caption,recursiveInputs]`. Internal group
hashes and cleared transitive subtrees cannot be recovered from observed
captions alone. Compare exact serialized input arrays and separately compare
the root's 16-lowercase-hex `depHash`. Recompute cleared subtree hashes from
the source graph; never accept opaque supplied transitive hashes.

## Module trace and import recurrences

Let `G(c,xs)=foldl(⊕,N(c),xs)`. For these selected configs:

```text
PackageExtra = N("@<packageBaseName>:extraDep")
LibraryExtra = N("<packageBaseName>/<libraryName>:extraDep") ⊕ PackageExtra
  [then ⊕ TextTrace(checker.s), only for ConAguaAsm]
Deps = N("deps") ⊕ LibraryExtra ⊕ ImportInfo.trace
Libs = N ⊕ G("import dynlibs", importLibraryOutputTraces)
         ⊕ G("package external libraries", externalOutputTraces)
         ⊕ G("module dynlibs", explicitDynlibOutputTraces)
         ⊕ G("module plugins", explicitPluginOutputTraces)
Options = foldl(⊕,N("options"), PureString("-D<name>=<value>") leaves)
ModuleDep = N(moduleName) ⊕ Deps ⊕ Libs.withCaption("libs") ⊕ L
          ⊕ SourceTextTrace ⊕ Options ⊕ Pure(isModule,"isModule")
          ⊕ Pure(Name,"Module.name") ⊕ Pure(package?,"Package.id?")
          ⊕ PureArray(leanArgs,"Module.leanArgs")
```

Options fold in `Name.quickCmp` order (hash first, structural tie-break), not
lexical/TOML order. All four library groups remain even when empty. Selected
`platformIndependent=None` means no platform leaf or nil-library substitution
in ModuleDep. `takeTrace` resets the ambient job trace before ModuleDep is
formed (`Build/Module:615–698`, stable `:557–639`). Package cache-handling
`Job.add` preserves the package extra trace. `inputTextFile` resets its trace,
so checker.s contributes its direct text trace without an extra nil wrapper.

For each local imported module define output groups using `F` in this order:
ordinary `O=N(importArts)⊕F(olean)`; meta
`M=N(importArts(meta))⊕F(olean)⊕F(ir.sig)⊕F(ir)`; all
`A=N(importAllArts)⊕F(olean)⊕F(server)⊕F(private)⊕F(ir.sig)⊕F(ir)`.
For legacy modules each group contains only olean with its distinct caption.
Initialize public/meta/all/legacy transitive traces at their captioned nils.
For each header occurrence, the direct ImportInfo trace mixes these two
operands in order:

| Importing context | First operand | Second operand |
|---|---|---|
| legacy importing module | imported legacyTrans | imported A.withoutInputs |
| module + import all | imported allTrans | imported A.withoutInputs |
| module + meta import | imported metaTrans | imported M.withoutInputs |
| module + ordinary import | imported publicTrans | imported O.withoutInputs |

The transitive accumulators are the exact `ModuleImportInfo.addImport`
recurrence (`Build/Module:342–426`, stable `:318–395`): legacy always mixes
legacyTrans+A; meta always mixes metaTrans+M; all chooses all+A, meta+M or
public+O by import flags; public updates only exported imports, choosing
meta+M or public+O. Each updated transitive accumulator immediately applies
`withoutInputs`; retain its computed hash. Nightly splits exportInfo from
metaExportInfo but importers fetch the latter (`:34–42,526–596`), preserving
these formulas for the selected non-postponed branch. Nightly leanir/deferred
IR recurrences do not authorize deferred artifacts: V2 rejects
`compiler.postponeCompile` and this design keeps that restriction.

## Native facet traces

Job `mapM` introduces `ambientTrace ⊕ inputJob.trace`; a fresh FetchM job has
ambient nil. `bindM` passes that state to its inner job. `collectArray` is an
ordered fold from a captioned nil (`Build/Job/Monad:129–148,222–307`). Preserve
these wrappers even when their hash is 1723. Native artifact builders save
their dependency trace, then reset their returned job trace to `F(output)`
(`Build/Common:735–765`); downstream dependencies use that output-content
trace, while its producer metadata must be checked separately.

| Facet | Exact dependency formula for the selected profile |
|---|---|
| module C output facet | `C=N("<module>:c") ⊕ F(c) ⊕ L` |
| C object with exports | `(((N ⊕ C) ⊕ L) ⊕ PureArray(["-O3","-DNDEBUG","-DLEAN_EXPORTING"],"traceArgs")) ⊕ P` |
| shared library/module plugin | `((((N ⊕ G("linkObjs",objects)) ⊕ G("linkLibs",libraries)) ⊕ PureArray(linkArgs,"traceArgs")) ⊕ L) ⊕ P` |
| module linkInfo | `((N ⊕ G("Module.moreLinkObjs",objects)) ⊕ G("Module.moreLinkLibs",libraries)) ⊕ PureArray(root.lib.linkArgs,"Module.moreLinkArgs")`, then caption `<module>:linkInfo` |
| executable | `(((N ⊕ LinkInfo) ⊕ PureArray(exeOnlyLinkArgs,"LeanExe.exeOnlyLinkArgs")) ⊕ L) ⊕ P` |

Module/object formulas are `Build/Module:1375–1476`, `Common:874–901`;
shared/link/executable formulas are `Module:1479–1575`, `Library`,
`Common:1044–1116`, `Executable:22–31`. Selected backend default/C uses C
objects regardless of whether Lean can additionally emit bitcode. Capability
still controls the allowed module output set and remains unresolved/null.
No explicit LLVM or postponed-codegen trace branch is authorized here.

Library shared objects use source-defined library-local DFS postorder and
native-facet order. Module plugins use their own object plus ordered direct
import libraries. Executable objects are root first, then ordered transitive
imports, each in native-facet order; selected extra objects/libs/external
libraries are empty. Selected executable `supportInterpreter=false` chooses
`linkInfoNoExport` and empty `exeOnlyLinkArgs`, but its default
`nativeFacets(false)` is `oFacet`; on Linux this delegates through `coFacet`
to `coExport`. Thus these executables still use the exported C-object formula
and `-DLEAN_EXPORTING`; `.c.o.noexport` is not authorized by this profile
(`Config/LeanLibConfig:108–113`, `Build/Module:1444–1478`). Selected library linkArgs
are empty, still contributing PureArray([]). Linux shared linking's
`linkDeps=false` suppresses library link arguments in `mkLinkArgs`, even
though library jobs remain in its dependency trace; do not erase those leaves.

The exact compiler/linker argv includes untraced material: includeDir,
`LeanInstall.ccFlags`, weak args, cc/linker paths and linker flags. Bootstrap
include overrides and macOS leaves are excluded only by the fixed selected
Linux/nonbootstrap profile. The whole tool identity, explicit search paths,
`CLANG_NO_DEFAULT_CONFIG`, rejected compiler overrides and exact raw command
evidence are independent prerequisites; depHash equality cannot replace them.

## Facts still needed before a concrete validator or launch

Deterministic from pinned sources: config merges; module/header flags;
source text hashes; typed pure-hash formulas; ordered local-import traversal;
known facet/path constructors; exact setup schema and trace recurrences.
The implementation must still prove its fast-parser, Name ordering, hash and
Job grouping translations against isolated source-derived fixtures. Expected
fixtures include duplicate Init imports, ordinary/meta/all diamonds, both
independent setup reachability dimensions, empty groups, untraced eager Lake
plugin, named-library/executable context collision, and Linux's no-export
linkInfo alias resolving to an exported object. An actual no-export object
is a negative fixture for this profile. Unknown branches must fail closed.

Required future authenticated observations are: both actual default audits;
fresh stage and exact predecessor inventories; concrete stage/output paths;
complete selected installed tool identity; actual `hasLLVMBackend` boolean;
detected githash and target agreeing with the selected pins/profile;
installation values obtained from opaque runtime getters such as C/linker
flags (`Config/InstallPath:124–145,280–319`); actual compiler-produced bytes
and mtimes; process/environment/raw outputs; and independent warning review.
An observation is a fixed typed value tied to raw evidence and pinned binaries,
not a hash callback or permission to choose whichever value matches a trace.

Context collisions must be resolved from the fixed fetch ordering or shown
equivalent before a concrete module graph is accepted. This design does not
claim that analysis is completed for the entire selected helper closure.
No source tree, accepted output, frozen artifact contract, runtime worker,
dispatcher, resource cap or actual evidence was changed by this design.
