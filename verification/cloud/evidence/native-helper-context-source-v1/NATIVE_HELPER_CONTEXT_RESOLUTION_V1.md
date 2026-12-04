# Source-only helper context resolution

This increment resolves the named-library/executable context ambiguity for the
fixed helper targets without inferring scheduler order. It calculates a finite
set of source-admissible `Module` values and checks a stronger invariant: every
reachable `(package,moduleName)` has one exact context constructor. Consequently,
whenever any memoized facet of that key is first demanded, that facet receives
the same context. No runtime setup, dependency hash, compiled output, capability
or actual first-demand event is observed or accepted here.

The fixed target order is read from `phase_templates` in frozen
`native-helper-build-transition-source-plan-v1.json` (`e7937859…`), agreeing with
the literal ordered table in `NATIVE_HELPER_BUILD_TRANSITION_DESIGN_V1.md`.
The sorted source-root inventory in the old artifact plan is not used as an
ordering substitute. S1/S2 have `ConLecheTests`; S3/S4 have the eight explicit
module roots followed by `romgen`, `e2e-l`, `e2e-ref`, `e2e-diff`.

## Closed constructors and context invariant

| Source constructor | Closure rule |
|---|---|
| CLI module lookup | Resolve the selected named library by reverse TOML library order. Fail closed if a selected module target aliases an executable root; none of these fixed module targets does. |
| Selected executable root | Construct its synthetic executable library using `LeanExe.toLeanLibConfig`, retaining the executable name and inherited package config. |
| Header `findModule?` / `findModules` | Select the last buildable library from config before testing source availability, then require its exact source. Never fall back to an earlier existing file or misclassify a config-owned missing import as nonlocal. Duplicate import flags/order do not alter this context set. |
| Reached library default/shared enumeration | Add each actual glob seed under that library's own context, then follow immediately same-library imports. Roots are not separately enumerated. |
| Module presetup/plugin and library shared recursion | Propagate the source-defined precompile/import/shared rules; track imported and library-enumerated contexts independently until the fixed point. |
| Self facet, native object, linkInfo and callback delegation | Preserve the existing Module value; transitive/precompile collections contain the imported values already included above. |

The selected configurations have no custom targets, extra module keys,
extern libraries, dynlibs, plugins, link objects or link libraries. The sole
allowed library `needs`, ConAguaAsm's `checker_s`, is an input-file key and
cannot construct a Module. The frozen Catalog rejects unsupported controls,
and the resolver separately rejects selected executable controls beyond
name/root/supportInterpreter. No custom target or hook is silently assumed
to preserve this invariant.

Global provider/name checks are per workspace, not across the separate
standalone and con-agua processes. Each local module name has one effective
provider, and library names are distinct. Intentional prefix overlap in the
standalone TOML is permitted: effective import ownership uses reverse library
lookup, and reached library globs are independently checked. Name-only Module
deduplication and library-name grouping cannot select a different provider.

Each output row binds a context identity `(kind,package,library-or-exe-name)`
to the immutable TOML constructor and source digest. The printed configuration
profile is an explanatory subset, not a replacement for that whole config
identity. The callback scheduler may vary order; the invariant is closed under
every context-producing edge above. It does not assume atomic fetch/create or
claim CLI order is a global event log. `Job.async` and deferred `mapM`/`bindM`
callbacks may use the shared build store.

`native_helper_context_resolution_v1.py` is pure. It uses the already pinned
V2 Catalog's source grammar/config checks but never calls its artifact registry.
Its `ir/object/plugin/default/shared` labels are context-propagation categories,
not an instantiated artifact/facet registry or claimed count of actual jobs.
Sorting only canonicalizes the set/report. The source calculation reads and
checks every inventory-listed Lean source and config used by the Catalog;
all V1/V2 sources/plans remain unchanged.

## Selected source calculation

The corrected source calculation found the following singleton context sets;
the final immutable calculation and hashes are recorded in the adjacent freeze
manifest after review.

| Phase pair | Source contexts | Context distribution |
|---|---:|---|
| S1/S2 | 560 | ConLecheBase 276, ConLecheModel 234, ConLecheCaps 36, ConLecheTests 14 |
| S3/S4 | 442 | ConAgua 311, ConRonArena 48, vendored ConLeche 45, ConRonBridge 17, Kraken 17, four executable roots |

Only the `ConLecheTests` default library collection is reached. No shared
library or module precompilation is reached in either selected closure; all
reached contexts have their precompile flags false. In particular the selected
Kraken imports do not reach KrakenTactics. This source fact closes the library
enumeration route for the four con-agua executable roots, in addition to their
having no reached importers. No actual plugin/build result is inferred.

For each of `ConAgua.Rom.Gen`, `ConAgua.E2E.Main`, `ConAgua.E2E.Ref` and
`ConAgua.E2E.Diff`, the only reachable context is its synthetic executable
library. Here "synthetic" means the library produced from the executable
configuration, not `Name.anonymous`: its actual name is the executable name.
Its hypothetical named ConAgua context remains explicitly excluded.
The profiles differ in kind/name, `allowNonModules` (false for the executable,
true for named ConAgua), and extra-dependency caption. Source paths, package id,
selected options, needs and native/precompile controls agree. `allowNonModules`
affects the source-defined warning policy; it is not permission to accept a
warning. Captions are serialized but not mixed into dependency hashes.
Agreement of these source profile fields is not a computed setup or depHash
agreement: actual artifact-dependent leaves are absent. The validator must
use the selected context, never whichever hypothetical context matches an
observed trace.
The reported captions use Lean's selected ASCII Name rendering: standalone
`«con-leche»/ConLecheTests:extraDep` and, for example,
`ConAgua/«e2e-ref»:extraDep`. `romgen` needs no escaping. Raw names are not
silently substituted for these source-defined captions.

The report lists imports with no local provider because Lake's `findModules`
returns an empty array for them. This is enough to determine the local context
closure. It does not assert installed artifact resolution or successful
compilation of those imports, and it does not fetch or read their built files.

## Evidence and limits

The 16 isolated tests block real process creation, filesystem reads/scans,
artifact-registry calls and locks after fixture setup. Positive fixtures cover
unique executable contexts and legitimate reverse-owner prefix overlap;
negative fixtures introduce an imported executable, a glob-enumerated root,
a shared-library enumeration collision, conflicting providers, unsupported
target controls, cycles, missing imports, missing later-owner files, malformed
Boolean fields, and unsupported caption Name forms. A permutation fixture checks
that the singleton context relation does not rely on top-level scheduling.

Principal source anchors are already frozen in
`native-helper-setup-trace-source-anchors-v1.json`: Config/Module, LeanExe,
LeanLib/LeanLibConfig/Workspace; Build/Module, Library, Target/Fetch, Infos,
Index, Fetch, Job/Monad; CLI/Build and Util/Store. Additional source
`Build/Job/Register.lean` is identical in both distributions, SHA256
`9765e051367d8254ca339107326f2134e55bd1d7fee1abe0889cf53d31ca22e9`:
`ensureJob` is synchronous error/log wrapping, not a scheduler guarantee.
The new source-anchor supplement also pins `Init/Data/ToString/Name.lean`,
`Init/Meta/Defs.lean` and `Lake/Load/Toml.lean` for Name captions and assigned
versus original package names. For these exact root/require declarations the
assigned package names agree with their original names. The calculator
executes/parses the same retained buffers it hashes, rather than reopening a
different code/plan buffer. Its first diagnostic result and exact earlier
calculator/resolver bytes remain preserved; that diagnostic lacks the later
generic ownership/type/caption guards and is not the final reviewed result.

This closes only the source-context ambiguity for these fixed inputs. It does
not implement or validate setup JSON, ordered trace hashing, artifact registry,
runtime workers, dispatchers, warnings, capability probes, default/stage audits
or resource approvals. All actual anchors stay null and `full_port_complete=false`.
