# Independent source review of failed-Main prefix design v1

The separate prepare/execute producer and read-only completed auditor are a
sound route for this exact historical generation. **Implementation is blocked
until a separately frozen design addendum resolves the three requirements
below.** This review does not authorize implementation, extraction, tests,
execution, certification or reuse.

Reviewed design: `432090a1a5aff7016cccbee758e1a28c5f10569c0467eefcb11b33acf20f81d2`.
Reviewed design record:
`a6f03b0820897f904bf3428430430ea335a612e343f503a9e508f88d87aaaa02`.

## 1. Bind the effective environment of every new command

The design binds the selected prefix inventory and historical runtime identity,
but does not explicitly require the new execute phase to install the selected
runtime environment. A pinned `coqchk` can otherwise load libraries through
inherited paths outside that inventory. The frozen Linux runner inherits its
parent environment and does not independently record an environment map.

The addendum must require all six `rocq_extend.runtime_paths(prefix)` values:
`ROCQLIB`, `COQLIB`, `ROCQRUNTIMELIB`, `OCAMLLIB`, `OCAMLPATH` and
`CAML_LD_LIBRARY_PATH`. It must reject unsupported `COQPATH`, `ROCQPATH`,
`OCAMLPARAM` and `OCAMLRUNPARAM` overrides and other active loader overrides,
including `LD_PRELOAD`, `LD_LIBRARY_PATH` and `LD_AUDIT`, unless a separately
reviewed exact value and complete loaded-library identity are supported. Bind
the actual effective PATH and absolute command/executable identities.

Put this exact execution environment contract in the new request/preflight and
an immutable control consumed by both fresh coqdep commands and the new kernel
receipt. The pinned new producer must install/check it immediately before each
command and recheck it afterwards; the independent auditor reconstructs the
same values and their receipt input anchors. A field merely claiming the
environment, without source-enforced application, is insufficient. No existing
runner or historical success/origin contract needs changing.

## 2. Make both fresh coqdep commands mandatory

The Markdown calls the two new coqdep passes “recommended,” while the JSON
requires two. Resolve this as a mandatory exact command sequence: fresh sort,
fresh adjacency, then recursive kernel. Both use the fixed 120 seconds,
1 GiB RSS and 7 GiB reserve. Their actual exact subset order/adjacency must
agree with the independently reconstructed closed subset. No old full-plan
coqdep receipt can substitute for either new namespace check.

## 3. Separate historical source provenance from the repaired working tree

The design's requirement that canonical “original external source controls”
remain unchanged is ambiguous after the authorized canonical QueueMutex repair.
Do not reset that repair or silently change the frozen 1,736-source future plan.
The following archived evidence resolves the required path strategy without
rewriting any historical command input path.

I inspected and hashed 1,456 selected regular archive members against the
preserved inventory: all 1,447 actual command receipts and nine selected
metadata/source members. This is not archive-wide rehashing or full receipt
validation. The actual receipt reference set is also anchored by the archived
failed result. None of these 1,447 receipt input maps names a repository
`rocq/*.v` working-tree source.

| Actual input class | Both historical coqdep commands | Each historical compile, including failure |
| --- | ---: | ---: |
| Canonical failed-generation staged `.v` | 1,722 | 1 |
| Canonical failed-generation prerequisite `.vo` | 0 | Actual imported prerequisites |
| Canonical failed-generation metadata | 5 | 5 |
| External frozen metadata/scripts | 11 | 11 |
| Repository working-tree `.v` | 0 | 0 |

The five generation controls are `identity.json`, `request.json`,
`source-plan.json`, `source-pins.json` and `origin-index.json`. The eleven
external controls are the original full-plan/pins JSON files, original
partial269 result/preflight JSON files and seven frozen helper scripts. Their
complete paths/hashes are in the accompanying archived-input evidence.
The failed receipt has exactly 49 inputs: one staged source, 32 prerequisite
objects and those 16 controls.

The historical plan row records
`rocq/SourceParallelWorkerQueueMutexAvailability.v` with hash
`fb07e024922de49bbb5a14d7a76cb87bb44902ebb277e2e37d4b7b05915a53e4`.
Both its archived original repository snapshot and canonical historical staged
source have that same hash. The current repaired working-tree source is a
different generation and is not a historical receipt input.

The new verifier must therefore:

1. Retain every original failed-generation, partial269 and ultimate fresh-build
   path used by actual historical receipts, and require those actual inputs
   and canonical frozen metadata controls to remain unchanged.
2. Validate all 1,722 historical staged source bytes and the frozen full-plan
   and complete pin maps. Validate historical repository provenance against
   the archive-anchored original source snapshots and their inventory/path
   bindings. Treat historical plan `path` strings as provenance labels when
   checking these historical sources, not as instructions to read the current
   mutable repository source.
3. Copy only the independently verified 1,713 historical source/object pairs
   into the new generation. Never insert current repaired source bytes into
   historical receipts, reinterpret a repaired source as old `fb07`, or rewrite
   receipt paths to archive paths. No arbitrary relocation adapter is needed.
4. Leave current repairs and future-source plans unchanged. A separately
   reviewed future consumer compares current source/import identities with the
   new historical subset, invalidates changed modules and their dependents,
   compiles all failed/repaired/new modules and checks its entire new closure.

This explicitly differs from the frozen success-only 573 auditor, which
rehashes `ROOT / entries[name]['path']` as a live working-tree condition. That
auditor must remain unchanged and must not be invoked with fabricated success
data or adapted by suppressing this check. The frozen 5172 partial-origin
verifier checks original staged sources plus immutable provenance records;
recursive verification of the original partial269 can remain unchanged.

## Requirements already adequately covered

- The exact 1,713-member contiguous, dependency-closed prefix, unique frontier,
  full 1,722 historical dependency contract, exact suffix and first failure are
  distinguished from counts. The 269 original-compiler/partial-copy/kernel/Main-copy
  histories remain distinct from 1,444 actual Main compilations.
- The last failure requires its own exact exit-1 receipt checker, actual 49
  inputs, four retained raw files, absent failed object/marker and separately
  collected historical outer exit. It cannot acquire a success receipt or
  invented `final-memory.json`.
- Fresh exclusive single-link copies, exact snapshots and copy records retain
  provenance; preparation and a new kernel result are different records.
- The new 16 GiB/3,600-second kernel requires 7 GiB reserve and 23 GiB measured
  admission headroom. Its complete recursive input set and four empty unsafe
  categories must be independently reconstructed, using one retained final
  evidence observer with exact supported toolchain membership.
- A producer's passing kernel result alone supplies no accepted certificate,
  origin permission or correspondence acceptance before the separate completed audit. Producer
  and review records retain `usable_as_origin=false`; a future consumer and its
  bounded authorization are separate reviewed work.
- Frozen 573, f8ec, d739 and 5172 contracts remain unchanged. Mathematical scope
  remains only the historical StopAvailability boundary among the seven Main
  targets; no failed suffix, old-worker recurrence, fairness or native identity
  is inferred.

## Inspection limits

Only design/source files, preserved JSON metadata and the selected archived
members were read. No live failed build, current proof toolchain or active proof
output was read; the archive as a whole was not rehashed. No recursive269
validator, completed verifier, compiler, coqdep, kernel, implementation, fake
test or proof lock was run. This source review supplies design requirements,
not a successful certificate. `proof_acceptance=false`,
`full_port_complete=false`, and `usable_as_origin=false` remain mandatory.
