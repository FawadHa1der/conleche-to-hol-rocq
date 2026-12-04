# Native Challenge scope: source investigation and separate workflow proposal

The failed ConAgua default attempt remains failed. Its two admitted declarations
are in the pinned `ConLeche.Challenge` module. The source graph supports a
separate, fresh build of explicit helper and proved-theorem roots that does not
select that module. This is a design proposal, not a successful build, a waiver
of admissions, or a change to the existing helper prerequisite D.

## Verified source facts

The retained investigation checks 3,217 source/control inputs before and after
calculation. It reads exactly the inventory-listed 915 standalone and 2,292
ConAgua `.lean` files plus selected configuration/control files. No installed
tool, generated object, native build output, process state or proof lock is
read. The calculation uses the previously reviewed pure Catalog/header model
at SHA256 `18bfac8d55c5d6bcacc35a387d743f16f82f7c84addf5a4995002d4fee081133`,
with filesystem/process/network/lock operations blocked during the calculation.
The graph traversal is independently implemented; the Lean header parser is
reused, not claimed to be an independently implemented Lean parser.

All 3,207 literal source headers have no import of `ConLeche.Challenge`.
This verifies the ordinary header claim rather than relying on its prose.
It does not inspect arbitrary body metaprograms, dynamic module loads or the
actual installed import resolution. Those remain separate runtime obligations.

| Source target set | Locally traversed modules | Challenge selected? |
|---|---:|---|
| Standalone `ConLecheTests` | 560 | No |
| Twelve nightly helpers, ConAgua-owned portion | 425 | No |
| Standalone `ConLeche.MainTheorem` | 535 | No |
| Vendored `ConLeche.MainTheorem` | 536 | No |

The 560 and 425 local helper sets match the corresponding portions of the
frozen hypothetical setup projection exactly. That prior projection supplies
17 additional Kraken modules for the nightly helper total of442. This
investigation does not reread Kraken or installed Lean/Std sources, authenticate
their current bytes, or replace the unresolved nonlocal-import gates. It also
does not accept the projected setup paths as actual setup metadata.

The source configurations explain the different default behavior:

- ConAgua's default targets include the `ConLeche` library. Its exact globs are
  `ConLeche` and `ConLeche.+`, with `srcDir = "vendor/con-leche"`. The catalog
  enumerates564 direct glob seeds, including `ConLeche.Challenge`. An incoming
  import is therefore unnecessary for that default build to select Challenge.
- Standalone default targets exclude the separate `ConLecheChallenge` library.
  Its capstone library explicitly roots `ConLeche.MainTheorem`. The unchanged
  standalone configuration explains why that default build does not select
  Challenge. No configuration edit is proposed here.

The standalone and vendored Challenge files are byte-identical, SHA256
`1168e264d46e4ed8e709345e15c1f8e1b6f9e5c6dc3cc1587e76afb603d902c9`.
Their MainTheorem files are also byte-identical, SHA256
`92929b2954450df89c868ece10a7d66b14c8b50582cf69108dc0e1d7b56e689b`.
For both declarations in both workspaces, the literal `theorem` header through
the type immediately before `:=` is byte-identical between Challenge and
MainTheorem. The retained report includes each complete header and hash.
MainTheorem's source bodies use `Cached.checkDecls_sound`/`Model.ofEnvModelM`
and the parser/preparation/accepted-False lemmas; they do not use Challenge.
This source equality is not an elaborated type or proof acceptance claim.

Standalone `comparator.json` explicitly pairs Challenge with MainTheorem and
lists the two names, with permitted axioms `propext`, `Classical.choice` and
`Quot.sound`. The pinned `ConLecheTests.Axioms` source imports MainTheorem and
contains guarded `#print axioms` expectations for both declarations. Neither
the comparator nor those guards ran in this investigation. The upstream
`tests/challenge.sh` intentionally permits the two challenge warnings; its
policy is not adopted by this proposal, and the script was not executed.

Identical MainTheorem text does not permit transferring the standalone result
to the nightly vendored context. The latter adds `ConLeche.Util.PtrEq`, and
five shared dependency sources differ: `ConLeche.Kernel.Expr`,
`ConLeche.Kernel.Name`, `ConLeche.Verify.Cached.DiscC3`,
`ConLeche.Verify.Cached.KnotC`, and `ConLeche.Verify.Cached.ParInstall`.
The selected toolchains and their native-provider boundaries also differ.

## Proposed separate workflow, not an amendment to D

The existing worker design begins with D, both successful default audits.
D remains unmet and that worker must not run under its current contract.
The existing default worker, strict auditor, stage builder/auditor and their
frozen success-only schemas remain unchanged. In particular, the receipt from
the failed ConAgua attempt must never acquire success fields or be treated as
an accepted origin.

The viable source-level alternative is a separately named **explicit native
closure workflow**, with new reviewed contracts and separate evidence. It
would start independently from pinned source and selected toolchain identity,
using a fresh stage containing no old `.lake` artifacts. It would copy no
object or trace from either the failed default generation or a successful
generation as a hidden baseline. The failed default can be bound as historical
diagnosis and for process scheduling, never as accepted prerequisite evidence.

Proposed ordered obligations are:

1. Review the new scope and source-derived target/closure contract. Keep the
   original pinned `.lean`, TOML, manifests and toolchain files unchanged.
   Use explicit target arguments, not the package's default target list.
   Retain each theorem/native fixture scope separately; the thirteen existing
   helpers do not by themselves include the vendored MainTheorem.
2. Define a fresh source-only staging contract and independent auditor. The
   current S0 auditor is conditional on D and cannot simply be reused with
   missing prerequisite fields. Preserve all of its source/Git/ownership and
   immutable-input protections in a separately reviewed version, with an
   honest new prerequisite schema. Exact selected distributions, Kraken,
   checker assembly and source/tool metadata still require authentication.
3. Close the selected Lean/Lake observation, provider, compiler flags,
   environment, nonlocal resolution and complete artifact-registry gates.
   The open observer V1 design correction and native-loader boundary do not
   disappear because Challenge is outside the selected source graph. If a
   probe was conditioned on D, its prerequisite contract also needs separate
   review before it can run in this independent workflow.
4. Cold-build the thirteen existing helper targets in their original two
   toolchain contexts under the serial monitored runner. No warning or
   admitted-declaration exception is permitted in the selected jobs or their
   dependency closure. Prove that actual requested/imported artifact paths
   match the source-derived registry, with no Challenge artifact or provider
   selected. An unexpected target, dynamic import, stale trace or outside
   dependency fails the new workflow; source absence alone is insufficient.
5. For a native theorem check under the nightly context, separately select
   `ConLeche.MainTheorem` and a small reviewed audit source. The source union
   of that root and the twelve helpers is916 ConAgua-owned modules, plus the
   historical17 Kraken helper modules; this933 count is a source proposal,
   not an accepted artifact or registry count. The audit source should prove
   explicitly typed aliases of the two original literal statements using
   the real MainTheorem declarations, and check the complete allowed axiom
   dependency lists. It must not import Challenge or use any admitted proof.
   Its future dependencies/contexts and actual outputs require fresh review.
6. Independently audit every actual build and exact no-build freshness replay:
   full source/tool/Git frames, artifact/setup/trace provenance, warning
   disposition, literal commands, native/ELF inputs, outputs, and terminal
   process/resource evidence. Derive required jobs from sources and actual
   authenticated ToolFacts, never from whichever files happened to appear.
   Keep literal theorem checks, build integrity and native fixture results
   distinct from compiler/ABI/ISA and full port correspondence.

This is additional work, not permission to claim that ConAgua's original
default build is admission-free. No actual roots, resource approval, request,
worker implementation, stage, observer or build is supplied here. A new
independent design review and root decision must precede implementation.
If any required helper actually depends on Challenge after full source and
runtime binding, this alternative is invalid and must stop without waiving
the admission check.

## Alternatives that remain unsupported

Rerunning the unchanged default recipe cannot remove its explicit Challenge
glob. Editing that glob, replacing Challenge proofs in a pinned tree, filtering
the warnings, running `tests/challenge.sh` as an acceptance substitute, or
accepting the old failed receipt would change or weaken the frozen claim.
None is proposed or authorized. Reusing old objects merely because the build
and freshness subcommands exited0 would likewise skip required provenance and
fresh source checks.

The source findings justify investigating the separate explicit-target
workflow. They establish no runtime, kernel, proof, compiler/ISA, Rocq/HOL or
full-port acceptance. `full_port_complete=false`.
