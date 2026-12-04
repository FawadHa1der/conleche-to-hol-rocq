# Explicit native targets and nightly theorem audit — design V1

This is a separate source design, not a modification of the default-build or
helper workflow. It proposes fresh native evidence for the thirteen named
helper targets and for the two exact vendored `ConLeche.MainTheorem` statements.
It neither implements a stager, observer, worker or auditor nor authorizes a
command. Every actual path, tool observation, registry, receipt, audit and
resource approval is null in the companion record. `full_port_complete=false`.

The original ConAgua default attempt remains failed: its two commands exiting
zero did not make its worker's admission rejection a success. The old helper
prerequisite D still requires two successful default audits and is unsatisfied.
No old schema is relaxed, no failed artifact is reused, and no new result may
be labelled a default result. Root cleared only this bounded source-design
direction in `native-challenge-scope-root-design-direction-v1.json`.

## Source scope and the census boundary

The accompanying census retains the complete bytes of all 915 standalone and
2,292 ConAgua inventory-listed Lean files and both original TOMLs. Plain
exclusive file copies, per-file identity/path bindings, original inventory
hashes and readback hashes support later independent re-parsing without access
to a live upstream tree. This is a source acquisition/calculation, not a build
or a proof result. Its exact outcome, grammar exclusions and hash anchors are
in the companion design record; this document does not override a census error.
The captured 60,307,599 source bytes passed full readback and unchanged-source
checks. All 3,207 Lean headers passed both selected parser checks; there were
zero unsupported headers, mismatches or literal Challenge imports.

Both the frozen Catalog and the stricter selected header parser must agree on
the ordered explicit imports within their admitted grammar. Module/prelude
status and exported/meta/all flags are retained separately. The stronger parser
retains the two source-defined implicit Init occurrences; a name-only Catalog
is not authority to discard their different roles. Unsupported header syntax
is a hard open obligation, not permission to fall back to a more permissive
parser. Full bytes, the consumed header boundary and parser identity make the
limited source-language claim inspectable. Header recognition does not certify
arbitrary later commands, generated imports, dynamic native loads or macros.

The frozen investigation's project-owned closures are:

| Root set | Standalone project | ConAgua project, including vendored ConLeche |
|---|---:|---:|
| Original helper targets | 560 | 425 |
| `ConLeche.MainTheorem` | 535 | 536 |
| Helpers union MainTheorem | 560 | 916 |

The nightly intersection is 45 project-owned modules. The old helper projection
additionally has 17 Kraken modules. Thus 933 is a **source candidate union** of
916 project rows plus those 17 historical Kraken rows; it is not a complete new
facet registry, a count of executed jobs, an installed-module closure, or the
closure of the future audit source. The old 442-context/270-object projection
must not be relabelled as a calculation for the expanded target set.

No literal header import of `ConLeche.Challenge` occurs in the recorded project
graph. The ConAgua ConLeche library's `ConLeche`/`ConLeche.+` glob directly seeds
that module during a library default build. A module IR target is different
from requesting this library default. The new complete facet fixed point must
establish that no reached shared/precompile/default enumeration reintroduces
Challenge; the header graph alone is insufficient. Challenge's unchanged source
remains in the staged source inventory even when no selected facet consumes it.
The source is never deleted, edited, hidden by an overlay, or declared accepted.

Standalone and vendored MainTheorem texts coincide, but five shared dependency
files differ and the vendor closure adds `ConLeche.Util.PtrEq`. Standalone
acceptance cannot supply a nightly theorem, object or axiom audit. The exact
cross-workspace comparison and both original source inventories remain inputs.

## New evidence lineage, independent of D

Use new, mutually disjoint schema tags for a proposed explicit source stage,
tool observations, root/context/facet plan, build/freshness transition, theorem
audit and terminal report. A future implementation must reject old default or
helper records as these new records. Existing pure algorithms can be imported
and hash-pinned, but importing a pure model does not import authority or bypass
its caller's authentication obligations.

The new stage must authenticate the original con-leche, con-agua and Kraken
source commits and complete source inventories independently. It acquires fresh
source-only trees in distinct canonical roots, with no old `.lake/build`,
compiled file, hardlink, output cache, generated setup, trace, warning store or
failed-attempt artifact. Original TOMLs, defaultTargets and toolchain files stay
byte exact. A separately named new stager/auditor may reuse reviewed acquisition
algorithms, but must not invoke the old success-only default gates with invented
records. This packet authorizes neither its implementation nor its execution.

Source materialization must specify local acquisition provenance honestly,
private Git object identity without alternates/common-dir/shared hardlinks,
exact manifest and Kraken placement, protected input boundaries and fresh real
private HOME/XDG/TMP directories. No dependency fetch or configuration fallback
may silently occur during a build. The precise source acquisition binary,
environment, allowed output set and serial resource request need a later review.

Actual selected tool distributions are separately authenticated immutable
inputs. The earlier failed default can identify historical expected pins but is
not an accepted artifact predecessor. New input verification checks current
complete tool bytes, internal aliases, executable resolution and external loader
providers under a later authorization; no such scan was done for this design.

An accepted initial source-only stage becomes historical after the first
authorized output. Later phases validate its saved acquisition evidence and the
exact accepted predecessor post-inventory against the current before-state.
They do not rerun an obsolete “currently fresh” test against a legitimately
built tree or pretend the old inventory is still the current state.

## Ordered roots and CLI/facet contract

The standalone phase retains the exact `ConLecheTests` **library IR** target.
It already contains MainTheorem and the original axiom guards. The nightly
phase preserves the twelve existing targets in their original order and then
adds the explicit **module IR** target `ConLeche.MainTheorem`:

1. `ConAgua.Checker.Prog`
2. `ConAgua.Checker.ProgTab`
3. `ConAgua.Checker.ProgI`
4. `ConAgua.Compiler.Run`
5. `ConAgua.Compiler.Abi`
6. `ConAgua.AsmFile.CrossCheck`
7. `ConAgua.E2E.Check`
8. `ConRon.Dump.Pins`
9. `romgen` (executable root `ConAgua.Rom.Gen`)
10. `e2e-l` (executable root `ConAgua.E2E.Main`)
11. `e2e-ref` (executable root `ConAgua.E2E.Ref`)
12. `e2e-diff` (executable root `ConAgua.E2E.Diff`)
13. `ConLeche.MainTheorem`

The eight original module roots and four executables retain their source pins,
ownership and kinds. `ConRon.Dump.Pins` belongs to vendor/con-ron. The selected
MainTheorem module belongs to vendor/con-leche, not to the standalone tree.

The source-defined build template is selected-Lake plus
`--no-cache --rehash --verbose build` and that exact target vector. The freshness
template is the same selected-Lake and vector with
`--no-cache --no-build --rehash build`. An empty vector or `build ConLeche`
is forbidden. These are design templates, not runnable approved argv: concrete
absolute executables, cwd, literal path spelling, environment, CLI semantics,
target resolution and resource limits remain separately reviewable inputs.

Before implementation, re-derive the expanded set's singleton context invariant
using the source-pinned resolver. Preserve reverse library lookup, package/name
identity, explicit globs, module versus executable synthetic-library contexts,
and inherited options. Do not choose a context from a matching observed setup
or assume CLI order is callback order. Any new context ambiguity, shared library,
precompile/plugin route, `needs` producer, unsupported target field or deferred
compilation configuration blocks this selected model until separately reviewed.
Explicitly prove whether `checker_s` or any other input-file producer is reached;
do not silently inherit the old subset's answer.

## Complete expected registry specification

The future registry is a closed source-derived fixed point, not a suffix
allowlist or an output-driven list. Its inputs are the complete authenticated
package sources/configurations; exact ordered roots and context constructors;
selected-source CLI and facet semantics; actual canonical package roots with
separate literal display strings; independently authenticated ToolFacts; one
primitive LLVM-capability Boolean per selected runtime; and a complete nonlocal
resolution/provider map. No observed trace supplies an expected source hash,
dependency hash, context, capability or permitted file.

Each row must identify package, module/library/executable key, context and facet,
all reachability reasons, direct source-defined ordered dependencies, producer
command class, exact canonical output path and literal source-projected path,
artifact kind, required companion set, sidecar target, descriptor position,
expected input-tree recipe and its source/code pins. Runtime content hashes are
null until actual owned bytes exist. Every row is regenerated independently.

The selected Linux/C artifact families are exhaustive only after that fixed
point passes the same no-unsupported-route conditions as the frozen models:

| Reached facet | Required outputs and companions |
|---|---|
| Every module IR | `.olean`, `.ilean`, C source, setup JSON, module trace and the model's hash sidecars |
| Module-system IR | Also `.olean.server`, `.olean.private`, `.ir.sig`, `.ir`, with exact ordered output descriptors and sidecars |
| LLVM-capable IR branch | Also `.bc` and its sidecar/descriptor, independent of choosing C for native objects |
| Exported C object | `.c.o.export` plus native trace and hash; default Linux `o` resolves here |
| Executable | Exact `.lake/build/bin/<name>`, native trace and hash; ordered root/import object and link inputs |
| Reached module plugin/shared library | Exact mangled `.so` plus trace/hash **only if** the expanded context/facet calculation and a reviewed validator support it; otherwise refuse |
| Source-owned warning/log output | Exact model-derived store/log records, including mandatory empty records; no arbitrary new file or warning admission |

The C/default selection does not authorize `.bc.o`, no-export objects, arbitrary
archives, `.ltar`, `.nobuild`, repeated `.hash.hash` or `.trace.trace`, delayed IR,
custom link flags or unmodelled files. Directory membership, empty directories,
source/Git/control rows, private cache/TMP and allowed zero-byte script locks
also belong to the complete transition registry. The before-only exception for
an absent recognized hash sidecar never permits deletion from a valid accepted
predecessor, and the final state requires every registered sidecar.

Derive and independently review both hypothetical capability branches without
calling either an observation. Bind the single observed Boolean to all packages
of that workspace only after the observer/provider gates pass. The standalone
and nightly installations remain independent. Re-run setup V3 derivation and
ordered trace/dependency hashing over **every** reached producer, using the
exact flagged imports, selected options, context, tool facts and own artifact
bytes. Complete local source graphs cannot stand in for installed Init/Lean/Std
artifacts or Kraken source/build providers.

**Current completion boundary:** the full new concrete registry is not
instantiated in this design. The source census and root lists are pinned; the
expanded singleton-context/facet calculation, new nonlocal-name vector, both
symbolic registry branches, future audit-source closure and actual ToolFacts
are mandatory open entries. No build request can be formed while any is null.
This bounded milestone explicitly leaves these source calculations to the next
review rather than transferring counts from the smaller old helper projection.

## Tool, environment, observer and native-provider gates

The corrected observer V2 is a source input, not an executable component of this
new workflow. Its old D prerequisite is preserved. A separately named observer
design/implementation must bind this new accepted source stage and selected
tools instead, preserving the corrected forty-name raw observation grammar,
twenty-four Env.vars assignments, four cache-name absence constraints, strict
JSON/type/limits, two lanes, ACK discipline and native-provider obligations.
Its source-name vectors must be recomputed for the expanded roots and audit
imports; the old sixteen/thirty-four vectors are not assumed complete.

The direct lane observes the selected runtime, installation and FFI getters.
The second lane observes the actual config-free Lake environment forwarded to
the identified selected Lean child. It does not recompute Env.compute in that
child. Exact runtime githash, versionStringCore, target, stage0=false and a
primitive LLVM-capability value are retained. No filename, source commit label,
previous distribution name or supplied expected value substitutes for a getter.

Neither lane alone proves that Lake and Lean use the same getter/native symbol
providers. Bind owned ELF bytes, interpreter, needed-library/search/configuration
inputs, relevant symbols/versions/relocations and selected runtime providers to
raw identified process/map checkpoints. The provider method remains an open,
separately reviewed implementation obligation. Matching filenames or `ldd`
output is insufficient; source provenance is not compiler/ELF/loader correctness.

Construct a complete fixed outer environment after rejecting inherited overrides
by name. Preserve unset versus empty. The selected paths and private roots,
locale, timezone, `LEAN_NUM_THREADS=1`, cold/no-cache controls and disabled Clang
default configuration must be concrete and reviewed. Reject ambient Lean/Lake/
Elan, loader, compiler, Git and workflow overrides, including LEAN_GITHASH and
all four cache-service inputs. Lake-derived child assignments are separately
derived, ordered and checked, not permitted ambient replacements. Audit exact
untraced flags, wrapper bytes, bundled compiler/archive tools and every file or
search path named by FFI/link options; missing tools cannot fall back to PATH.

The project-free observation is not the later workspace search path. Independently
derive actual package-prefix search order, root-first lookup, main/companion/
transitive installed artifact resolution and no shadowing from earlier workspace
roots. Missing deeper files in the first matching root fail rather than retrying
a later root. Authenticate full tool/provider inventories before and after, not
just named OLeans. These gates apply again to the future theorem audit command.

## Nightly statement, axiom and compiled-trust audit

Add a separately pinned **audit source outside all upstream package trees**.
It must import the freshly built nightly MainTheorem under the exact derived
workspace environment. It cannot use a standalone OLean, modify a TOML, redefine
the original constants, import Challenge, introduce an axiom or supply a result
flag that the outer auditor treats as authority. No such source is implemented
by this document.

The future audit must elaborate independently typed aliases of both originals,
retaining their complete types, universe `w`, arbitrary `V : Type w`, the
`SetTheory V` instance and **every** `pins : List NatOpPinSet`:

* `ConLeche.model_exists`: for each declarations array and environment, an
  actual equation `checkDecls .verified pins ds = .ok env` entails
  `Nonempty (Model V env)`.
* `ConLeche.no_False_declaration`: chunks satisfying the exact
  `Frontend.jsonWithTheoremFalse` template entail an error in the exact
  builtinPreludeE / parseChunks / preparePrelude / verified checkDecls chain.

Copy the expected statement syntax from the pinned MainTheorem source and
independently compare elaborated types/universe parameters, not pretty-printed
strings or a weaker proposition. Alias proof values reference the original
theorems. Check both originals and aliases, and retain their normalized structural
type/proof dependency evidence. The model premise is not erased, the template
does not become “every representation of False,” and the pure chain does not
become a theorem about a native executable's every run.

The exact expected logical axiom list is the source-pinned list
`[propext, Classical.choice, Quot.sound]` for each of the two original statements
and its typed alias; the nightly result must establish that exact list afresh.
Reject missing/extra/duplicate declarations, `sorryAx`, changed names/types,
unbound universe variables and unexplained imported axioms. Retain all raw output
with exact type-safe structural records and separately parsed messages. A
standalone Axioms guard is evidence for its own build only; its source text
supplies a reviewed expected list, not nightly acceptance.

Axiom enumeration does not certify compiled behavior. The new audit must
separately inventory and review the full source/import/native trust surface:
unsafe declarations, extern/native providers, `implemented_by`, `computed_field`,
`csimp` substitutions and their theorem justifications, initializers and dynamic
loads, plus any compiler-side evaluation mechanism relevant to imported proof
terms. It must explain the five changed shared dependencies and vendor PtrEq
explicitly. A grep count or allowlist hash alone is not semantic correspondence;
unknown constructs/providers stay blockers. The exact scanner, selected-source
APIs, serialization and its complete list of reviewed exceptions are open work.

A proposed command form is selected Lake's reviewed workspace `env` forwarding
the selected Lean to the external audit source with no output-artifact flags.
Its actual argv, imports, output behavior, expected file set and resource
profile are null until separately source-reviewed. Prefer no compiled audit
artifact; if elaboration needs one, a separately reviewed source/facet registry
must add it before any write. `#print axioms` alone is not this complete audit.

## Serial phase and acceptance sequence

| Stage | Required independently checked result |
|---|---|
| E0 | New fresh source-only stage, exact three source repositories and empty build roots |
| E1 | New two-lane observations for each selected installation, runtime/provider/environment resolution closed |
| E2 | Complete expanded context/facet/registry plan, both hypothetical branches, then exact selected branch bound to E1 |
| E3/E4 | Standalone cold explicit ConLecheTests build, then identical no-build rehash; separate whole-state audits |
| E5/E6 | Nightly cold exact thirteen-target build, then identical no-build rehash; separate whole-state audits |
| E7 | New nightly typed-statement, exact-axiom and compiled-trust audit with independent raw evidence validation |
| E8 | Combined terminal source/tool/provider/control/artifact membership and identity closure, scope report |

E2's source-only calculation can precede E0/E1; no actual selected branch can.
E3 and E5 remain cold in their respective fresh roots. E7 imports only accepted
E6 artifacts, retains source/tool inputs unchanged and has its own receipt. All
commands are serial under the unchanged shared runner. Every build, freshness,
observer lane and theorem check has one concrete runner request/receipt, rather
than hiding multiple phases behind a single successful outer exit.

Prior proposals (not approvals) are 2 GiB/1,800 seconds for source acquisition,
2 GiB/300 seconds per observer, 16 GiB/43,200 seconds for a cold build and
8 GiB/7,200 seconds for freshness/auditing, all with a 7 GiB live reserve. The
new larger nightly closure and complete observer evidence have not been measured.
Future concrete plans must independently review these envelopes or select new
versioned ones. There is no reuse of failed-default timing as evidence of fit.

The runner's exact policy, new-session child identity, request/receipt input
maps, direct/native descendants, memory samples, cgroup paths/limits/OOM counters,
timeouts, cleanup and final headroom must agree. Any nonzero, resource stop,
admission refusal, malformed output, warning rejection or cleanup failure
preserves a failed generation. No failed prefix becomes a success via a subset
or a missing output. The only accepted limited logical boundary is the one
explicitly described by the new schema.

Retain raw evidence and full before/after inventories across every phase.
Finish all provenance callbacks before the final filesystem-only observer that
rechecks file bytes/identities, exact memberships including directories,
lexical/canonical aliases, tool/provider inputs, all prior receipt/log/sample
files, controls and private roots. Return retained validated anchors only.
Source symlinks, hardlinks or private-root substitutions fail; supported tool
aliases need explicit complete topology/member coverage. This is finite
persistent-mutation detection, not an atomic snapshot or OS isolation theorem.

## Evidence schemas and failure tests required before implementation use

Every record has an exact closed schema and primitive types, caller-selected
SHA-256 anchors for prerequisite/result/request/identity/plan/source records,
explicit actual/null distinction, ordered commands and strict JSON. Source
labels are not mutable current-path authority. A new result records scope and
false full-port/default/replacement flags; it cannot grant arbitrary downstream
reuse. No general resume, relocation or chained-certificate facility is part of
this design. Each implemented component and completed auditor needs independent
source and adversarial-fixture review before a concrete root launch decision.

Required negative families include Challenge entering through a newly reached
library facet; missing/changed/unsupported header; changed main type or axiom;
mixed capability Booleans; config/CLI fallback; provider/nonlocal shadowing;
synthetic trace or wrong context; omitted object/setup/input tree; wrong primitive
types; unregistered artifact; compiler escape outside the reviewed trust map;
default-success substitution; inherited/failed artifact reuse; cache/override
presence including empty values; wrong receipt policy/PID/start identity;
partial or stale post-inventory; late log/source/tool/alias/member changes;
disappeared/malformed process observations; and any final callback that mutates
an earlier observed evidence class. Positive cases must cover both hypothetical
LLVM capability branches and legitimate bounded sidecar changes without making
them runtime facts. These are future test obligations, not completed tests.

## Full-goal disposition and next bounded milestone

Success here would provide fresh evidence about these exact native targets and
the two nightly statements under their retained premises. It would not complete
the old default gate, accept Challenge, prove a Lean compiler/loader/ABI/ISA
refinement, discharge Rocq/HOL source correspondence, establish worker fairness
or whole runtime execution, or close all allocating/termination obligations.
All those requirements and final audits remain on the original full-port map.
The new route is additional necessary evidence, never a replacement completion
criterion. Old failed evidence and controls remain byte exact.

The next bounded source milestone is to review this census/design independently,
then authorize a pure expanded context/facet/provider projection and separately
specified audit source/serialization/CLI binding. It must produce the complete
expected registry for both hypothetical branches and an explicit unresolved
nonlocal/native-provider list. Only after those open gates are resolved should
new stager/observer/worker/completed-auditor implementations and adversarial
fixtures be proposed. Actual launch authorization remains a later concrete step.
