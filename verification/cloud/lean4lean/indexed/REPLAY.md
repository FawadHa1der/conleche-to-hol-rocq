# Checking the indexed results

## Reachable histories

[Reach](reach/README.md) includes a parallel replay and the source
pin for LeanPort. From `verification/cloud/lean4lean`, run
`python3 -B indexed/reach/replay.py`. Supply `--lean-root "$LEAN_ROOT"`
to compare upstream sources as well. Add
`--build "$NEW_DIR" --jobs 4` to compile into a new directory.
Reach used Rocq 9.2 and OCaml 5.4.1. Its two final recursive checks
each covered 412 libraries. The 247 compiled objects matched across
the staged and clean builds. The new 20 modules have 173 closed
queries. The additional pinned InferSoundness file has eight.

## Earlier runs

Run from `verification/cloud/lean4lean` with the LeanPort source at
`5aaf5789ca978a823f2bca76d8882281b61cdf79`. The builds here used
Rocq 9.3.1 and OCaml 5.5.2. The two toolchain extractions and two
arity trees ran on the same host and used the same kernel implementation.

## General numeral operators, selector thresholds and executable decisions

Three paired runs following `740f7afee` add 49 modules with 347
named proof queries per side. Every query returned `Closed under the
global context`. Every build ran `rocq check -o -bytecode-compiler yes`
recursively over its complete target list without exclusions.
The dependency closures overlap. The library counts below are
per recursive check on one side.

| Layer | Source through | Modules | Queries | Libraries | LeanPort | Joint | Manifest and transcript mutations rejected |
|---|---|---:|---:|---:|---:|---:|---:|
| [Grove](grove/README.md) | `10565e499` | 30 | 212 | 835 | 20 | 477 | 22 + 46 |
| [Canopy](canopy/README.md) | `c23a70a37` | 12 | 80 | 843 | 20 | 477 | 23 + 84 |
| [Verdict](verdict/README.md) | `0096d7228` | 7 | 55 | 849 | 20 | 477 | 24 + 59 |

Each summary has `<none>` for axioms, type-in-type, unsafe
(co)fixpoints and assumed positivity. The separate indices-not-mattering
field lists eq_true, eq_dep, Joint.WrappedRunPattern.pat and eq.
The raw recursive transcripts differ between the two sides.
The compiled project object hashes and normalized records match.

The new SHA-256 pins preserve the earlier records through Chord.

* [Grove archive](../../evidence/lean4lean-grove-pair-v1.json.xz) and [reviewer](grove_pair.py)
  `958d1a2ca93783ceef862145c5330f3dca4a5a4c062935cab1760c1b1efd39d6`
* [Canopy archive](../../evidence/lean4lean-canopy-pair-v1.json.xz) and [reviewer](canopy_pair.py)
  `a26970fe9d093d8b2ffc337de5c59be75f2862f77bfdd7cbff3574c4e601f9ed`
* [Verdict archive](../../evidence/lean4lean-verdict-pair-v1.json.xz) and [reviewer](verdict_pair.py)
  `5ecdca8808d8280a3e2e186671fd1ad039a5465ab57f6a91f6e71f96772f1296`

The offline and source-pinned reviews followed the full ancestry.
The source-pinned run checked both fresh directories at each new
layer and rejected the indicated changes in memory. This includes
deletion of a kernel constant entry for every proof in Canopy and
Verdict and 42 selected constants in Grove. The reviews validate
records. They do not run the kernel.

```sh
python3 -B indexed/verdict_pair.py
python3 -B indexed/verdict_pair.py --lean-root /workspace/leanport --controls \
  --fresh /dev/shm/verdict-left-v1 --fresh /dev/shm/verdict-right-v1
```

To repeat the builds in Bash, start with a matching toolchain and
the corresponding parent directories through J as described below.
Choose three nonexistent output paths. Repeat on the other side with
its own matching parents and fresh paths. The bounded search in
`Grove.Bound` runs during compilation and recursive replay.

```sh
parents=("$T" "$H" "$B" "$C" "$S" "$L" "$D" "$P" "$X" "$F" "$Z" "$U" "$V" "$R" "$K" "$W" "$J")
G=/dev/shm/fresh-grove
A=/dev/shm/fresh-canopy
Y=/dev/shm/fresh-verdict
python3 -B indexed/grove/build.py "${parents[@]}" "$G"
python3 -B indexed/canopy/build.py "${parents[@]}" "$G" "$A"
python3 -B indexed/verdict/build.py "${parents[@]}" "$G" "$A" "$Y"
python3 -B indexed/verdict_pair.py --fresh "$Y"
```

The separate syntax experiments use `node indexed/grove/check.mjs`
and `node indexed/verdict/search.mjs`. They do not contribute proof
evidence. No change to `full_port_complete=false` or
`proof_acceptance=false` follows from these scoped results.

## Church triples and higher-order iteration

[Chord](chord/README.md) through `72db3e63b` extends Weave.
Two fresh builds each returned all 64 `Print Assumptions` answers
closed under the global context. Each recursive
`rocq check -o -bytecode-compiler yes` covered all eight targets
without exclusions and checked 798 libraries, including 20 LeanPort,
469 Joint and 14 Weave modules. Weave and Chord together add
40 modules and 280 proof queries on each side. Their dependency
closures overlap. Each was checked separately on the same host
using the same Rocq kernel version.

Both Chord summaries have empty fields for axioms, type-in-type,
unsafe (co)fixpoints and assumed positivity. The separate field for
indices not mattering lists eq_true, eq_dep, Joint.WrappedRunPattern.pat
and eq. Before replay, we corrected a stale query
for `repeat`. The final records name `Chord.Growth.repeat_action`
and require that exact constant in the kernel transcript.

The [paired archive](../../evidence/lean4lean-chord-pair-v1.json.xz)
has SHA-256
`611bc0c77f23a7d2d13dea04cf798caef59866944613b2638753db6413315622`.
The [reviewer](chord_pair.py) binds both builds to the Weave pair
and earlier evidence. The raw kernel logs differ and normalized
results match, including compiled object hashes. Offline and
LeanPort-pinned ancestry checks passed. The latter matched both
fresh directories and rejected 21 manifest and 24 transcript
mutations in memory.

Review records from `verification/cloud/lean4lean` without running
Rocq. The two optional fresh paths should point to matching builds.

```sh
python3 -B indexed/chord_pair.py
python3 -B indexed/chord_pair.py --lean-root /workspace/leanport --controls \
  --fresh /dev/shm/chord-left-v1 --fresh /dev/shm/chord-right-v1
```

To run the kernel again select matching tools and parent directories
through W as described below, then choose a new path for J. Repeat
with the other side for paired evidence.

```sh
J=/dev/shm/fresh-chord
python3 -B indexed/chord/build.py "$T" "$H" "$B" "$C" "$S" "$L" "$D" "$P" "$X" "$F" "$Z" "$U" "$V" "$R" "$K" "$W" "$J"
python3 -B indexed/chord_pair.py --fresh "$J"
```

`node indexed/chord/trees.mjs` tested 185 bodies in a wider grammar.
The proof of minimality covers left-associated triples with all
factors at least two. The enumeration supplies no proof evidence.
Keep `full_port_complete=false` and `proof_acceptance=false`.

## Two independent definitions and sharp policy cutoffs

[Weave](weave/README.md) through `20b81fd0f` has 32 modules.
Two fresh compilations each returned 216 responses of
`Closed under the global context` in declaration order. Each
ran `rocq check -o -bytecode-compiler yes` recursively over all 32
targets without exclusions. Each checked 808 libraries, including
20 LeanPort, 469 Joint and 18 Least libraries. Both runs used the
same Rocq kernel version and host. The raw kernel transcripts differ.
The normalized evidence and corresponding object hashes agree.

Both kernel summaries report no axioms, type-in-type dependencies,
unsafe (co)fixpoints or assumed positivity. The indices-not-mattering
field lists eq_true, eq_dep, Joint.WrappedRunPattern.pat and eq.
These are local results for this dependency closure. The separate
195-target audit and the full correspondence remain open.

The new [archive](../../evidence/lean4lean-weave-pair-v1.json.xz)
has SHA-256
`a4442759425c40027a6b58b687886b51f515454322429c69521fb77c22e28f4a`.
The [reviewer](weave_pair.py) extends the Least pair and all its
ancestors. Offline and LeanPort-pinned checks passed. The latter
compared both fresh directories including sources, compiled objects
and logs. In memory, all 20 manifest and 23 transcript changes were
rejected. None of the earlier archives were replaced.

Review the records from `verification/cloud/lean4lean`. These
commands do not run Rocq. The optional fresh paths should point to
corresponding local outputs.

```sh
python3 -B indexed/weave_pair.py
python3 -B indexed/weave_pair.py --lean-root /workspace/leanport --controls \
  --fresh /dev/shm/weave-left-v1 --fresh /dev/shm/weave-right-v1
```

To execute a fresh recursive check, first select a toolchain and
the matching parent directories T through K described below. W
must be a new directory. Repeat with the other toolchain and
corresponding parents for the second check.

```sh
W=/dev/shm/fresh-weave
python3 -B indexed/weave/build.py "$T" "$H" "$B" "$C" "$S" "$L" "$D" "$P" "$X" "$F" "$Z" "$U" "$V" "$R" "$K" "$W"
python3 -B indexed/weave_pair.py --fresh "$W"
```

The independent `node indexed/weave/check.mjs` experiment with
Node v24.22.3 reproduced the doubling cutoffs. It also found a
smaller candidate in a three-numeral grammar. The Chord layer above now proves
that result for left-associated triples. Neither experiment enters the kernel evidence.
Keep `full_port_complete=false` and `proof_acceptance=false`.

## Least fuel and the one-row classification

The [Least series](least/README.md) through `46daeb44d` adds 23
modules with 258 named proofs. Both fresh compiles returned
`Closed under the global context` on every query. Each recursive
`rocq check -o -bytecode-compiler yes` checked all 23 targets
without exclusions, covering 781 libraries including 20 LeanPort
and 469 Joint modules. The installations use the same Rocq kernel
version on the same host. Object hashes and normalized evidence
agree. Raw kernel transcripts differ.

Both summaries list no axioms, type-in-type dependencies, unsafe
(co)fixpoints or assumed positivity. The separate field for
indices not mattering lists eq_true, eq_dep, Joint.WrappedRunPattern.pat
and eq. The source uses decidable equality on formulas in Model.unpack.

The [archive](../../evidence/lean4lean-least-pair-v1.json.xz) has
SHA-256 `190c6f0242681a884e83a9c5cc4de86aa1fb3d67ecfa2b78050b87a2860ca408`. The [reviewer](least_pair.py) checks the Relay
parent and its full ancestry. Offline and LeanPort-pinned reviews
passed. Both fresh directories matched the evidence, including
sources, compiled objects and transcripts. The reviewer rejected
19 manifest changes and 17 transcript changes in memory.

From `verification/cloud/lean4lean`, review the records without
running Rocq. The two `--fresh` paths are optional and should
point to local outputs if present.

```sh
python3 -B indexed/least_pair.py
python3 -B indexed/least_pair.py --lean-root /workspace/leanport --controls \
  --fresh /dev/shm/least-left-v1 --fresh /dev/shm/least-right-v1
```

For a fresh replay, use one side's toolchain and matching parents
through R as in the next section. Choose a new output path on each
side. Repeat with the other toolchain and parents.

```sh
K=/dev/shm/fresh-least
python3 -B indexed/least/build.py "$T" "$H" "$B" "$C" "$S" "$L" "$D" "$P" "$X" "$F" "$Z" "$U" "$V" "$R" "$K"
python3 -B indexed/least_pair.py --fresh "$K"
```

The independent experiment `node indexed/least/check.mjs` exercises
finite syntax, proof search, single contractions and batch counts.
It also tests an inlined composition that motivates the next proof.
The experiment contributes no proof assumptions. This evidence
does not complete the 195-target audit. Keep `full_port_complete=false`
and `proof_acceptance=false`.

## Guarded computation, graph certificates and the width spectrum

Sources through `b66168514` add [Relay](relay/README.md) with 21
modules and 223 named proofs, plus [BinaryCost](binarycost/README.md)
with four modules and 30 named proofs. Both fresh builds returned
253 closed `Print Assumptions` answers in declaration order. Each
ran `rocq check -o -bytecode-compiler yes` recursively on all 25
targets without exclusions. Each checked 800 libraries including
20 LeanPort and 469 Joint modules. They used the two installations
of the same Rocq version described above.

Both summaries report no axioms, type-in-type dependencies, unsafe
(co)fixpoints or assumed positivity. The separate field for indices
not mattering lists eq_true, eq_dep, Joint.WrappedRunPattern.pat
and eq. The 25 object hashes and normalized evidence agree across
sides. The raw kernel transcripts differ.

The [paired archive](../../evidence/lean4lean-relay-pair-v1.json.xz)
has SHA-256 `febda310e43c647f3e34126cbca2289ea9e0be6e895e602ef35accb7bc0aa5f2`.
The [reviewer](relay_pair.py) joins **both** Total and Beta and
checks the earlier ancestry. Offline and source-pinned reviews
passed. The latter also matched both fresh builds and rejected
18 manifest changes and nine transcript changes in memory.
The following commands review existing records without running Rocq.

```sh
python3 -B indexed/relay_pair.py
python3 -B indexed/relay_pair.py --lean-root /workspace/leanport --controls \
  --fresh /dev/shm/relay-left-v1 --fresh /dev/shm/relay-right-v1
```

Omit the two `--fresh` arguments if these local outputs are absent.
For a new compilation and replay, first build both siblings as in
the next section. Use one side's sourced toolchain and matching
parents throughout, with an unused output directory.

```sh
R=/dev/shm/fresh-relay
python3 -B indexed/relay/build.py "$T" "$H" "$B" "$C" "$S" "$L" "$D" "$P" "$X" "$F" "$Z" "$U" "$V" "$R"
python3 -B indexed/relay_pair.py --fresh "$R"
```

Repeat with the other toolchain and parents and a different output
path. Separate finite experiments run with Node.

```sh
node indexed/relay/check.mjs
node indexed/binarycost/search.mjs
```

The closure evaluator regression and the finite price searches are
described in the two linked research notes. Neither enters the proof
chain. The 195-target audit remains open. Keep `full_port_complete=false`
and `proof_acceptance=false`.

## Head lets, saturation and guarded beta batches

Sources through `033573b71` add 34 modules with 339 named proofs.
Two fresh builds per series ran all Print Assumptions commands in
declaration order. All 339 answers on each side were closed under
the global context. All six recursive executions used
`rocq check -o -bytecode-compiler yes` on every target without
exclusions. The kernels use the same version on the same host.
Library counts include imports and overlap.

| Series | Modules | Queries | Libraries per replay | New negative controls |
|---|---:|---:|---:|---:|
| [Zeta](zeta/README.md) | 30 | 278 | 773 | 21 |
| [Total](total/README.md) | 3 | 38 | 776 | 22 |
| [Beta](beta/README.md) | 1 | 23 | 296 | 22 |

Each kernel summary reports no axioms, type-in-type dependencies,
unsafe (co)fixpoints or assumed positivity. The separate field for
indices not mattering lists eq_true, eq_dep and eq, plus
Joint.WrappedRunPattern.pat for Zeta and Total. Within each pair
the object hashes and normalized evidence agree and the raw kernel
transcripts differ. The 65 negative controls change manifest entries
or transcript markers in memory. These checks concern the archives.
They do not extend the historical full-port audit.

The [Zeta archive](../../evidence/lean4lean-zeta-pair-v1.json.xz)
extends Forty. [Total](../../evidence/lean4lean-total-pair-v1.json.xz)
and [Beta](../../evidence/lean4lean-beta-pair-v1.json.xz) both
extend Zeta. Run **both** sibling reviewers for full coverage.
The reviewers check the pinned archive digests and parent chain.
The historical reviews passed offline and pinned to LeanPort.
All new pairs were also compared with their fresh files. A packing
process started before the Zeta pin was written failed its digest
check. A fresh process verified the recorded digest before creating
the Total archive. No pin or check was bypassed.

From `verification/cloud/lean4lean`, these commands review evidence
without invoking Rocq. Omit the last two options for offline review.

```sh
python3 -B indexed/total_pair.py --lean-root /workspace/leanport --controls
python3 -B indexed/beta_pair.py --lean-root /workspace/leanport --controls
```

For fresh compilation use the variables T through F in the section
below, including the sourced toolchain. Each output path must be
unused. Keep the previous builds as parents.

```sh
Z=/dev/shm/fresh-zeta
U=/dev/shm/fresh-total
V=/dev/shm/fresh-beta
python3 -B indexed/zeta/build.py "$T" "$H" "$B" "$C" "$S" "$L" "$D" "$P" "$X" "$F" "$Z"
python3 -B indexed/total/build.py "$T" "$H" "$B" "$C" "$S" "$L" "$D" "$P" "$X" "$F" "$Z" "$U"
python3 -B indexed/beta/build.py "$T" "$H" "$B" "$C" "$S" "$L" "$D" "$P" "$X" "$F" "$Z" "$V"
python3 -B indexed/zeta_pair.py --fresh "$Z"
python3 -B indexed/total_pair.py --fresh "$U"
python3 -B indexed/beta_pair.py --fresh "$V"
```

Repeat with the second toolchain, matching right-hand parents and
fresh output paths. The completed builds are cached under
`/dev/shm/{zeta,total,beta}-{left,right}-v1`. Use `--fresh`
twice to compare both sides at once. The following finite
experiments require Node and do not run any proof checker.

```sh
node indexed/zeta/search.mjs
node indexed/zeta/lets.mjs
node indexed/beta/batches.mjs
```

Keep `full_port_complete=false` and `proof_acceptance=false`.

## Metadata, total references and four simultaneous queries

The new sources through `dd3fbf8d3` add three series, 42 modules
and 298 named proofs. Both builds of each series queried every
named proof with Print Assumptions in declaration order. Every
answer was closed under the global context. Each fresh replay
used `rocq check -o -bytecode-compiler yes` recursively on all new
modules with no exclusions. Bytecode compilation is needed for the
earlier Count.Shared certificate. Matching object hashes, different
raw kernel transcripts and identical normalized evidence were checked
between each pair. Both toolchains use the same Rocq kernel version.

| Sources | Modules | Queries | Libraries per replay | Extra mutation tests |
|---|---:|---:|---:|---:|
| [Peel](peel/README.md) | 28 | 207 | 730 | 18 |
| [Slots](slots/README.md) | 8 | 57 | 666 | 19 |
| [Forty](forty/README.md) | 6 | 34 | 670 | 20 |

All six summaries reported no axioms, type-in-type dependencies,
unsafe (co)fixpoints or assumed positivity. The separate field for
inductives relying on indices not mattering lists eq_true, eq_dep,
Joint.WrappedRunPattern.pat and eq. Library totals include imports
and overlap. The earlier 210 indexed archives, their 1,320 objects,
1,128 indexed modules and 8,982 queries are unchanged. Front, Bridge,
Count, Live and Depth remain separately counted. No full-port flag
has changed.

The [Peel](peel_pair.py), [Slots](slots_pair.py) and
[Forty](forty_pair.py) reviewers pin
[the first pair](../../evidence/lean4lean-peel-pair-v1.json.xz),
[the second pair](../../evidence/lean4lean-slots-pair-v1.json.xz)
and [the third pair](../../evidence/lean4lean-forty-pair-v1.json.xz).
The last review includes both earlier pairs and all their ancestors.
Offline and LeanPort-pinned transcript reviews passed. The latter
checked the fresh outputs on both sides and rejected 57 additional
in-memory mutations across the three series. Reviews read records
and hashes without invoking Rocq. From `verification/cloud/lean4lean`
run the following commands for the cumulative review.

```sh
python3 -B indexed/forty_pair.py
python3 -B indexed/forty_pair.py --lean-root /workspace/leanport --controls
```

To replay the new kernels start with the parent directories described
below, including both Count parents. The scripts validate the incoming
source and object inventories and require unused output directories.

```sh
source /tmp/sid/env
export TMPDIR=/dev/shm
T=/dev/shm/lean4lean-mixed-v1
H=/dev/shm/front-left-v1
B=/dev/shm/bridge-left-v1
C=/dev/shm/repeat-calls-left-v1
S=/dev/shm/vm-shared-left-v1
L=/dev/shm/live-left-v1
D=/dev/shm/depth-left-v1
P=/dev/shm/fresh-peel
X=/dev/shm/fresh-slots
F=/dev/shm/fresh-forty
python3 -B indexed/peel/build.py "$T" "$H" "$B" "$C" "$S" "$L" "$D" "$P"
python3 -B indexed/slots/build.py "$T" "$H" "$B" "$C" "$S" "$L" "$D" "$P" "$X"
python3 -B indexed/forty/build.py "$T" "$H" "$B" "$C" "$S" "$L" "$D" "$P" "$X" "$F"
python3 -B indexed/peel_pair.py --fresh "$P"
python3 -B indexed/slots_pair.py --fresh "$X"
python3 -B indexed/forty_pair.py --fresh "$F"
```

For the second side use `/tmp/toolchain-v1/env`,
`/dev/shm/lean4lean-mixed-reproduction-v1`, the six right-side
parents and new output paths. The cached fresh pairs are in
`/dev/shm/peel-{left,right}-v1`, `/dev/shm/slots-{left,right}-v1`
and `/dev/shm/forty-{left,right}-v1`. The JavaScript experiments
can be rerun with Node and are separate from the proof records.

## Live endpoints, arities and metadata depth

The proof sources through `eea871641` and `4d7c68615` add 21 modules
and 162 closed named assumption queries in two disjoint new series.
There were four successful recursive kernel checks. The two copies
of each series produced identical object hashes and assumption logs,
and distinct raw kernel logs. Both Rocq installations ran on this
host. Neither pair represents an independent kernel implementation.

| Series | Modules | Queries | Libraries per replay | Project imports and targets |
|---|---:|---:|---:|---|
| [Live](live/README.md) | 18 | 145 | 708 | 18 Live, 13 Count, 13 Bridge, 8 Front, 467 Joint, 20 LeanPort |
| [Depth](depth/README.md) | 3 | 17 | 178 | 3 Depth, 2 Front, 9 LeanPort |

Each kernel summary reported no axioms, type-in-type dependencies,
unsafe (co)fixpoints or assumed positivity. The separate indices
category lists eq_true, eq_dep and eq, plus Joint.WrappedRunPattern.pat
for Live. Live uses `rocq check -o -bytecode-compiler yes` to reproduce
the Count.Shared certificate. Depth uses `rocq check -o`. Neither
excludes imports from recursive checking.

From `verification/cloud/lean4lean`, review the archived transcripts
with the following commands. Reviews do not start a new kernel run.

```sh
export LEAN_ROOT=/workspace/leanport
python3 -B indexed/live_pair.py
python3 -B indexed/live_pair.py --lean-root "$LEAN_ROOT" --controls
python3 -B indexed/depth/audit.py --controls
```

[Live review](live_pair.py) checks the prior indexed records and
the Bridge and Count pairs before checking the
[Live archive](../../evidence/lean4lean-live-pair-v1.json.xz).
Both the offline and source-pinned review paths passed. The latter
rejected ten more manifest edits and six transcript edits.
[Depth review](depth/audit.py) independently authenticates the
namedmixed record digests and the Front pair before checking its
[own archive](depth/pair.json.xz). Six more mutation tests passed.
Both fresh outputs on each series were checked against the records.
The 210 historical indexed archives retain their previous counts of
1,320 project objects, 1,128 indexed modules and 8,982 queries.
Bridge, Count and Live together add 56 modules and 479 queries
outside those counts. Depth is listed separately, as is Front.

To make fresh builds use the following commands. The two Count
directories must come from the calls and shared drivers described
below. [Live build](live/build.py) checks the pinned source and
object inventories of both and merges them into a fresh directory
only when every shared hash agrees. Depth uses the earlier Front
objects and LeanPort directly.

```sh
source /tmp/sid/env
export TMPDIR=/dev/shm
T=/dev/shm/lean4lean-mixed-v1
H=/dev/shm/front-left-v1
B=/dev/shm/bridge-left-v1
C=/dev/shm/repeat-calls-left-v1
S=/dev/shm/vm-shared-left-v1
L=/dev/shm/fresh-live
D=/dev/shm/fresh-depth
python3 -B indexed/live/build.py "$T" "$H" "$B" "$C" "$S" "$L"
python3 -B indexed/depth/audit.py --build "$T" "$H" "$D"
python3 -B indexed/live_pair.py --fresh "$L"
python3 -B indexed/depth/audit.py --fresh "$D"
```

For the other side use `/tmp/toolchain-v1/env`,
`/dev/shm/lean4lean-mixed-reproduction-v1`, the four right-side
parent directories and new destinations. The paired runs used
`/dev/shm/live-{left,right}-v1` and
`/dev/shm/depth-{left,right}-v1`. No historical archive was replaced.
A failed shortcut was to use count-calls alone for the typed 26-row
proof. That directory lacks Count.Shared. The successful driver
checks both parent archives. The proposed additive depth charge
also failed on the checked examples. See [Depth](depth/README.md)
for the proved replacement.

`full_port_complete=false` and `proof_acceptance=false`.

## Named agreement and binary spectra

From `verification/cloud/lean4lean` run the following to check the
compressed records. The source-pinned form also tests intentional
corruptions. Neither command starts a new Rocq process.

```sh
export LEAN_ROOT=/workspace/leanport
python3 -B indexed/spectrum_pair.py
python3 -B indexed/spectrum_pair.py --lean-root "$LEAN_ROOT" --controls
```

[bridge_pair.py](bridge_pair.py) first checks the prior records
using many_pair.py. Its new archive is pinned over both namedmixed
and the separate direct head pair. [spectrum_pair.py](spectrum_pair.py)
checks four more pairs, with all shared object hashes compared.
Each pair contains both original compiler transcripts and recursive
kernel logs. The digests cover the entire compressed archives.
No historical archive, source pin or audit result was replaced.

| Series | Local modules | Closed queries | Recursive libraries | Project libraries in the closure |
|---|---:|---:|---:|---|
| frontbridge | 16 | 186 | 677 | 16 Bridge, 8 Front, 466 Joint, 20 LeanPort |
| count-prices | 11 | 79 | 621 | 11 Count, 5 Bridge, 8 Front, 408 Joint, 20 LeanPort |
| count-calls | 13 | 95 | 628 | 13 Count, 6 Bridge, 8 Front, 412 Joint, 20 LeanPort |
| count-pure | 11 | 66 | 173 | 11 Count |
| count-shared | 5 | 31 | 167 | 5 Count |

Each row gives figures per toolchain. Count shares ten modules between
prices and calls, and four of those also occur in pure and shared. Its union
is 22 modules and 148 named queries. With Bridge this adds **38
modules and 334 queries**, outside the historical indexed union
and the earlier direct checks. Each arithmetic replay imports no
LeanPort, Front, Joint or Bridge objects. Its four shared modules
must agree byte for byte with the versions replayed in the public
correspondence. The two installations use the same Rocq version
and the same host. Both offline and source-pinned reviews passed.
All ten successful raw builds were also compared to the archived
sources, object hashes and transcripts.

### Fresh builds

Use one of the two matching namedmixed trees and the corresponding
Front tree described below. The local folders named mixed here were
verified against the **namedmixed** result digests. Earlier archives
named mixed have a different identity. Each destination must be new.

```sh
source /tmp/sid/env
export TMPDIR=/dev/shm
T=/dev/shm/lean4lean-mixed-v1
H=/dev/shm/front-left-v1
B=/dev/shm/fresh-bridge
python3 -B indexed/link/build.py "$T" "$H" "$B"
python3 -B indexed/count/replay.py prices /dev/shm/fresh-prices --trees "$T" "$H" "$B"
python3 -B indexed/count/calls.py "$T" "$H" "$B" /dev/shm/fresh-calls
python3 -B indexed/count/replay.py pure /dev/shm/fresh-pure
python3 -B indexed/count/shared.py /dev/shm/fresh-shared
python3 -B indexed/bridge_pair.py --fresh "$B"
python3 -B indexed/spectrum_pair.py --fresh prices /dev/shm/fresh-prices \
  --fresh calls /dev/shm/fresh-calls --fresh pure /dev/shm/fresh-pure \
  --fresh shared /dev/shm/fresh-shared
```

For the second copy use `/tmp/toolchain-v1/env`,
`/dev/shm/lean4lean-mixed-reproduction-v1`,
`/dev/shm/front-right-v1` and new destination names. The object
hashes and assumption transcripts must agree across both copies.
The raw kernel logs differ, including the library locations.

The Bridge and count-calls suites use `rocq check -o`. The three
finite search suites use `rocq check -o -bytecode-compiler yes` for
VM conversion. All targets and dependencies undergo recursive
checking. There is no admit or norec switch. The four principal
assumption categories are empty. The checker separately lists
indices not mattering for eq_true, eq_dep and eq, plus
Joint.WrappedRunPattern.pat on the three suites importing Joint.

### Failures and controls

* The first count-prices replays without VM conversion were
  interrupted during Lower.normal_last. The two successful price
  runs used replay.py with `--compiled` pointing to those respective
  fresh compilation directories. The driver copied the original
  sources, compiler transcripts and objects to new directories.
  It verified the source hashes and compiler versions, then started
  recursive checking from scratch. Omit that option for an entirely
  fresh build as above.
* The first calls replays and first VM price replays reached kernel
  success, then failed the import inventory. StronglySorted adds
  exactly Stdlib.Sorting.Sorted and Stdlib.Sets.Relations_1 beyond
  the pinned parents. The corrected checker recognizes these two
  additional libraries explicitly. The final pairs use new replays.
* A first arithmetic compilation finished the expensive negative
  computation but the final wrapper passed an implicit argument
  positionally. The final proof makes the arguments explicit and
  uses a separately proved last-two-step test. The abandoned
  compilation is excluded from the evidence.
* The earlier controls cover 216 indexed and three direct edits.
  Thirteen further edits test Bridge, including parent pins, both
  dependency families, the source and kernel constants. Thirty-two
  more test the four Count manifests and transcripts. These are
  tests of the reviewers. They add no proof judgments.

The new [semantic results](link/README.md) and [cost spectra](count/README.md)
describe the separate JavaScript experiments and their scope.
Keep `full_port_complete=false` and `proof_acceptance=false`.

## Complete marker counts, neutral calls and named discovery

From `verification/cloud/lean4lean` use [many_pair.py](many_pair.py).

```sh
export LEAN_ROOT=/workspace/leanport
python3 -B indexed/many_pair.py
python3 -B indexed/many_pair.py --lean-root "$LEAN_ROOT" --controls
```

Review authenticates the archive and manifest digests and rechecks
sources, exact query order, command records, transcripts, object
inventories and kernel summaries. It compares shared objects and
compiler transcripts against the previous series on each side.
The five pairs below have distinct parent and kernel hashes with
matching proof objects and closed queries. Review does not execute
Rocq. The first attempt stopped at the duplicate-series guard.
The short names neutral and mixed were already in the historical
inventory. The new records now use neutralbatch and namedmixed.
The archive bytes were unchanged and both review commands were
restarted from the beginning. Historical records remain intact.

Both reviews passed over **210 archives, 1,320 distinct project
objects, 1,128 indexed modules and 8,982 named queries**.
The source-pinned run rejected 216 intentional changes to the
indexed records, including 30 new manifest and 10 new transcript
edits. It also rejected three independent transcript changes in
the separate cycle archive.

All ten new indexed recursive checks passed. All 280 new queries
in 40 indexed modules closed on each installation. For these pairs
and the two direct suites below, the kernel summaries reported no
axioms, type-in-type, unsafe (co)fixpoints or assumed positivity.
The indices-not-mattering lists include eq_true, eq_dep and eq.
The linked indexed series also list Joint.WrappedRunPattern.pat.
The direct suites do not. Both completion flags remain false.

| Series | Parent | Recompiled prefix | Objects | Libraries | Queries | New modules | New queries |
|---|---|---|---:|---:|---:|---:|---:|
| many | signal | sides and phasecut | 516 | 680 | 3,275 | 11 | 92 |
| neutralbatch | linked | priorfast | 670 | 837 | 4,458 | 10 | 62 |
| neutralplus | linked | neutralbatch | 677 | 844 | 4,508 | 7 | 50 |
| neutralcurve | linked | neutralplus | 680 | 847 | 4,528 | 3 | 20 |
| namedmixed | linked | neutralplus | 686 | 853 | 4,564 | 9 | 56 |

The counts for each row apply to each installation separately.
The many series uses both extensions of phaseedge. The two final
linked series share neutralplus. Duplicate prefixes count once
in the cumulative union.

### Fresh replay

Supply a matching pinned policy tree and an unused output directory.
For example, with the first toolchain

```sh
source /tmp/sid/env
export TMPDIR=/dev/shm
python3 -B indexed/many_pair.py --lean-root "$LEAN_ROOT" --series namedmixed \
  --build /dev/shm/lean4lean-linked-v1 /dev/shm/namedmixed-fresh
```

For the second side start with `/tmp/toolchain-v1/env`, parent
`/dev/shm/lean4lean-linked-reproduction-v1` and a different fresh
directory. Use the corresponding signal trees for many. Each
build recompiles the listed extension over the pinned object
tree, runs the assumption queries and recursively checks all
targets with `rocq check -o`.

### Separate checks against LeanPort

```sh
python3 -B indexed/neutral_cases.py /dev/shm/lean4lean-linked-v1 /dev/shm/neutral-fresh
python3 -B indexed/head/audit.py
python3 -B indexed/head/audit.py --build /dev/shm/lean4lean-linked-v1 /dev/shm/front-fresh
```

* [Direct generated controls](neutral_examples.txt) closed 437
  examples per installation over all 23 ordered arrow shapes through
  five leaves. Each recursive replay checked 174 libraries, nine
  from LeanPort. The text file contains digests and summaries.
* [Cyclic head expansion](head/README.md) closed 74 queries in nine
  independent source modules on each side. Each recursive replay
  checked 179 libraries, six from LeanPort. The [paired archive](head/pair.json.xz)
  contains the logs. The cumulative driver also verifies the six
  imported object hashes against both linked parents.
* Neither direct suite imports Joint. These results are outside
  the indexed counts. Finite JavaScript experiments are listed in
  [MANY](MANY.md), [NEUTRAL](NEUTRAL.md), [MIXED-PRIOR](MIXED-PRIOR.md)
  and [the cycle analysis](head/README.md).

The host exposed 17.6 GiB RAM and five CPUs. Its cgroup
allowed 16 GiB and four CPUs with no swap. The persistent overlay
had under 0.5 MiB free. Builds reused host RAM storage and caches.
To limit memory peaks, the second many, neutralbatch and neutralplus
kernels paused for about 306, 62 and 18 seconds respectively.
The two neutralcurve compiler drivers briefly paused between jobs.
The memory cgroup recorded one historical OOM kill at the start
of this work and no increase through the last replay.

In development, arithmetic search on nested maxima was replaced
by explicit domination lemmas in [ManySep](ManySep.v). The public
image proof uses explicit reduction facts after slow search.
A long counterexample proof became short after directing the
contradiction to the intended equality. [HeadCases](head/HeadCases.v)
records the corrected loose-variable expectation. The paired
replays use only the final sources.

---

## Query rounds, the width-four hierarchy and inferred old declarations

Review the current archive with [phase_pair.py](phase_pair.py)
from `verification/cloud/lean4lean`.

```sh
export LEAN_ROOT=/workspace/leanport
python3 -B indexed/phase_pair.py
python3 -B indexed/phase_pair.py --lean-root "$LEAN_ROOT" --controls
```

The reviewer checks archive and manifest hashes, source bytes, the
query inventory and order, command records and raw transcripts.
It checks common objects and compiler output against the appropriate
earlier pair. Each pair requires different parent and kernel hashes,
with agreement on proof objects, queries and assumption summaries.
The reviewer does not execute Rocq. For this run the historical prefix
was reviewed while the builds ran. The two paths used
`atlas_pair.verify` followed by `phase_pair.extend`, exactly the
composition used by `phase_pair.verify`.

Both reviews passed for **200 archives, 1,280 distinct project
objects, 1,088 indexed modules and 8,702 named queries**.
The source-pinned review rejected 176 deliberate in-memory
changes, including 36 manifest and 12 transcript changes in
the six new series.

All 288 new named queries in 57 modules closed under the global
context on both installations. All twelve recursive replays passed.
The kernel summaries agree with their respective parents. The
categories for axioms, type-in-type, unsafe (co)fixpoints and
assumed positivity are empty. The indices-not-mattering lists
include eq_true, eq_dep and eq, plus Joint.WrappedRunPattern.pat
for the linked parent. Both completion flags remain false.

### Fresh builds

For each side use its pinned parent and a new output directory.
For example, in a shell with the first toolchain available

```sh
source /tmp/sid/env
export TMPDIR=/dev/shm
python3 -B indexed/phase_pair.py --lean-root "$LEAN_ROOT" --series sides \
  --build /dev/shm/lean4lean-signal-v1 /dev/shm/sides-fresh
```

For the other installation source `/tmp/toolchain-v1/env` and
supply the corresponding `-reproduction-v1` parent. For priorfast
use the linked parent. Each series recompiles its ordered prefix
over the pinned parent. Recursive `rocq check -o` then covers all
targets in that tree. Counts below are per side, with the last
two columns relative to the prefix.

| Series | Parent | Recompiled prefix | Objects | Libraries | Queries | New modules | New queries |
|---|---|---|---:|---:|---:|---:|---:|
| phases | signal | one | 452 | 616 | 2,909 | 9 | 46 |
| phasewide | signal | atlas and phases additions | 480 | 644 | 3,052 | 7 | 32 |
| priorfast | linked | appendpick | 660 | 827 | 4,396 | 16 | 79 |
| phaseedge | signal | phasewide | 489 | 653 | 3,106 | 9 | 54 |
| phasecut | signal | phaseedge | 495 | 659 | 3,128 | 6 | 22 |
| sides | signal | phaseedge | 499 | 663 | 3,161 | 10 | 55 |

The [round analysis](PHASES.md) uses the signal parent. The
[automatic prior reader](SLICE.md) uses the linked parent.
phasecut and sides both extend phaseedge. The narrow phases
series is also rebuilt inside phasewide. Repeated sources and
their assumption queries count once in the union.

The host had five visible CPUs, a four-CPU cgroup quota, about
17 GiB visible memory, a 16 GiB memory cgroup and no swap.
The persistent overlay reported under 0.5 MiB free. The builds
used the existing host RAM checkout, temporary storage and caches.
One phaseedge kernel was paused for about 216 seconds to keep four large checks
from peaking together. The memory cgroup recorded one historical
OOM kill before this work and no increase during these checks.
Two temporary development trees gave inconsistent dependencies
for PhaseSerial. Recompiling dependents against the same tree
resolved that mismatch. Exploratory arithmetic proofs that split
nested subtractions were interrupted and replaced with the two
shorter displacement lemmas in [SideShrink](SideShrink.v).
The paired builds use only the final source files.

### Separate direct replay

[The direct tests](slice_examples.txt) import only standard
libraries and LeanPort. They are separate from the indexed counts.

```sh
source /tmp/sid/env
python3 -B indexed/slice_cases.py /dev/shm/lean4lean-linked-v1 /dev/shm/slice-fresh
```

Both sides passed all 322 examples over 23 arrow-tree domains,
including exact old and extended tables in two orders. Each
recursive kernel checked 174 libraries, including nine LeanPort
libraries and no Joint modules. Source, objects and assumption
logs matched. The kernel transcript digests differed. The
[checker](slice_cases.py) pins the generated source and requires
a check for each example. Four assumption categories are empty.

The independent JavaScript experiments are described separately
in [PHASES](PHASES.md) and [SLICE](SLICE.md). The original
`node arrows/experiment.mjs` controls also passed over 626 trees
times six terms, 36 products and reduction controls.

---

## Complete marker costs, hardest splits and mixed-prefix admission

From `verification/cloud/lean4lean`, use the cumulative reviewer

```sh
export LEAN_ROOT=/workspace/leanport
python3 -B indexed/atlas_pair.py
python3 -B indexed/atlas_pair.py --lean-root "$LEAN_ROOT" --controls
```

[atlas_pair.py](atlas_pair.py) checks the entire historical
[pick series](pick_pair.py) first. The two review paths read archived
evidence. They do not execute Rocq. To overlap this work with the
kernel runs, each path evaluated `pick_pair.verify` on the historical
prefix and passed its result to `atlas_pair.extend` when all the new
pairs had been archived.

Both reviews passed for **188 archives, 1,223 distinct project
objects, 1,031 indexed modules and 8,414 named queries**. The
source-pinned review rejected 128 deliberate in-memory edits,
including 18 manifest edits and six transcript edits on these
three new pairs.

All 145 new named queries in 27 modules closed under the global
context. The six completed recursive checks agree with their
prefixes on the assumption summaries. The categories for axioms,
type-in-type, unsafe (co)fixpoints and assumed positivity are empty.
The indices-not-mattering lists contain eq_true, eq_dep and eq,
with Joint.WrappedRunPattern.pat also present on the linked side.
The compiler logs and proof object hashes match across each pair.
The standalone example counts below are separate.

The following counts are per side. Prefixes were recompiled on both
sides. The atlas pair also recompiles TwinProbe and the eight
one-outside modules. Their overlapping sources, compiler output and
objects are checked against the two earlier series. Those nine modules
and their 57 queries are counted only once in the cumulative union.

| Pair | Parent | Prefix | Objects | Libraries | Queries | New modules | New queries |
|---|---|---|---:|---:|---:|---:|---:|
| [atlas](ATLAS.md) | signal | outerpack and nine reused files | 464 | 628 | 2,974 | 16 | 81 |
| [appendpick](APPEND-PICK.md) | linked | pick | 644 | 811 | 4,317 | 6 | 42 |
| [atlassummit](HARDEST-SPLIT.md) | signal | atlas | 469 | 633 | 2,996 | 5 | 22 |

The first atlassummit replay on the first installation was killed
during the recursive kernel stage. The memory cgroup recorded one
out-of-memory kill while the two large linked checks and both
selector checks overlapped. All 46 extension files had compiled.
That run contributes no archive. Its incomplete directory and log
were retained under the RAM-only suffix `.oom1`. The first side
was rebuilt from the original signal pin in a fresh directory
after memory pressure dropped. Stagger these checks on 16 GiB
machines. The other side did not need to restart.

Each side used its own pinned parent with a fresh directory, its
own toolchain extraction and recursive `rocq check -o`. Both sides
used the same host and Rocq implementation. To build an individual
series from its matching pinned parent, for example

```sh
source /tmp/sid/env
python3 -B indexed/atlas_pair.py --lean-root "$LEAN_ROOT" --series atlassummit \
  --build /dev/shm/lean4lean-signal-v1 /dev/shm/summit-fresh
```

Use a previously unused destination. For appendpick supply
`lean4lean-linked-v1`. The second installation used
`/tmp/toolchain-v1/env` with the matching `-reproduction-v1` parent.
Each compressed pair is in `verification/cloud/evidence`. The
reviewer pins the archive and both uncompressed manifest hashes,
checks compiler and kernel transcripts against manifests, and
requires both completion flags to remain false.

### Independent direct checks

The [78 mixed-prefix examples](append_examples.txt) are separate
from the indexed counts. Run [the direct checker](append_cases.py)
with each installation and its pinned linked parent

```sh
source /tmp/sid/env
python3 -B indexed/append_cases.py /dev/shm/lean4lean-linked-v1 /dev/shm/cases-fresh
```

The [generator](append-cases.mjs) emitted identical source on each
side. The objects and closed assumption transcripts matched. Both
recursive kernels checked all examples and 174 libraries, including
nine LeanPort libraries and no Joint imports. The four safety
categories were empty. The recorded kernel digests differ. These
are concrete cases. The JavaScript dependency-closure search and
integer split scans are separate finite experiments.

---


## Two outside coordinates and arbitrary declaration names

From `verification/cloud/lean4lean` the current cumulative reviews are

```sh
export LEAN_ROOT=/workspace/leanport
python3 -B indexed/pick_pair.py
python3 -B indexed/pick_pair.py --lean-root "$LEAN_ROOT" --controls
```

Both reviews passed. They check archives without running Rocq.
The source-pinned path also checked LeanPort source bytes and
rejected **104** deliberate in-memory changes. Of these, 24
manifest changes and eight transcript edits exercise the four
new pairs. The cumulative review covers **182 archives, 1,196
distinct project objects, 1,004 indexed modules and 8,269 named
queries**. The runs reviewed the historical prefix while the new
kernels were running and applied `pick_pair.extend` on completion.

[The driver](pick_pair.py) checks all pre-existing
[stream results](stream_pair.py) first. All four new layers were
built twice from distinct pinned parent trees with fresh compilation
of the indicated prefix. The counts here are **per side** and
overlap across layers. Added modules and queries are relative
to the indicated prefix.

| Pair | Parent | Prefix | Objects | Libraries | Queries | New modules | New queries |
|---|---|---|---:|---:|---:|---:|---:|
| [two](TwinExact.v) | signal | edge | 443 | 607 | 2,861 | 8 | 52 |
| [latch](OutsideLow.v) | signal | edge | 437 | 601 | 2,822 | 2 | 13 |
| [outerpack](OutsidePack.v) | signal | latch | 439 | 603 | 2,836 | 2 | 14 |
| [pick](PickEnd.v) | linked | stream | 638 | 805 | 4,275 | 13 | 117 |

Each of the eight fresh builds included recursive `rocq check -o`.
All 196 new named queries closed under the global context. The
corresponding compilations agree on object and compiler log hashes.
All summaries agree with their respective prefixes. The four
categories for axioms, type-in-type, unsafe (co)fixpoints and
assumed positivity are empty. The indices-not-mattering lists
are unchanged, including `Joint.WrappedRunPattern.pat` only on
the linked side. Both installations used the same Rocq kernel
implementation and host.

To replay one series, activate the matching installation, supply
its original pinned parent and choose an unused output directory.
For example, with the cached first installation and parent

```sh
source /tmp/sid/env
python3 -B indexed/pick_pair.py --lean-root "$LEAN_ROOT" --series outerpack \
  --build /dev/shm/lean4lean-signal-v1 /dev/shm/outerpack-fresh
```

Choose `two`, `latch` or `outerpack` for a signal parent and `pick`
for a linked parent. The reproduction installation used
`/tmp/toolchain-v1/env` with the corresponding reproduction trees.
Run from the correct checkout. The first attempt to start the
second pick build had a shell working-directory error and could
not import `stream_pair`. It stopped before staging. The fresh
retry ran successfully. Historical evidence was left intact.

The full-port acceptance criteria are separate.
`full_port_complete=false` and `proof_acceptance=false`.

## One outside coordinate and mixed forwarding streams

From `verification/cloud/lean4lean` use these cumulative reviews.
The second command checks the supplied LeanPort source bytes and
adds the negative controls. Neither command without `--build`
executes Rocq.

```sh
export LEAN_ROOT=/workspace/leanport
python3 -B indexed/stream_pair.py
python3 -B indexed/stream_pair.py --lean-root "$LEAN_ROOT" --controls
```

[stream_pair.py](stream_pair.py) calls [edge_pair.py](edge_pair.py)
and extends its complete results. All three new pairs have two
fresh compilations, independent parent trees and recursive `rocq
check -o` runs with Rocq 9.3.1 on this host. Counts below are for
one side of each pair. Each layer recompiles the indicated prefix
and checks it against the prior evidence for that side.

| Pair | Base | Prefix | Project objects | Libraries | Named queries | Added modules | Added queries |
|---|---|---|---:|---:|---:|---:|---:|
| [solo](SoloExact.v) | signal | edge | 439 | 603 | 2,839 | 4 | 30 |
| [one](ONE-OUTSIDE.md) | signal | edge | 443 | 607 | 2,863 | 8 | 54 |
| [stream](STREAM.md) | linked | compose | 625 | 792 | 4,158 | 7 | 57 |

The offline and source-pinned cumulative review paths passed.
**174 archives, 1,171 distinct project objects, 979 indexed modules
and 8,073 named queries** are included. All 141 new named queries
closed under the global context. The source-pinned run rejected
72 changes in memory, including 18 additional manifest changes and
six altered transcripts. Corresponding runs have matching project
object and compiler hashes. Kernel summaries agree with each
prefix, including no axioms, type-in-type, unsafe (co)fixpoints
or assumed positivity. The indices-not-mattering lists include
`eq_true`, `eq_dep` and `eq`, plus `Joint.WrappedRunPattern.pat`
in the linked layer. This does not address the separate full-port
acceptance criteria.

The lossless `lean4lean-{solo,one,stream}-pair-v1.json.xz` records
use the edge format with both full manifests and all raw transcripts.
The driver checks the outer digest, both manifest pins, source and
command inventories and per-command output hashes. Each build used a
full parent tree verified with `layers.pinned`, without rebuilding
the parent. To repeat, activate the relevant installation in a clean
shell and choose unused directories for outputs. Run again with
the corresponding reproduction trees.

```sh
python3 -B indexed/stream_pair.py --lean-root "$LEAN_ROOT" --series solo \
  --build "$SIGNAL_TREE" "$FRESH_SOLO"
python3 -B indexed/stream_pair.py --lean-root "$LEAN_ROOT" --series one \
  --build "$SIGNAL_TREE" "$FRESH_ONE"
python3 -B indexed/stream_pair.py --lean-root "$LEAN_ROOT" --series stream \
  --build "$LINKED_TREE" "$FRESH_STREAM"
```

Use sufficient disk or RAM-backed space. See [the continuation
note](ADVANCE.md) for the sparse checkout. The stored records are
independent of the continued availability of build caches.

## Forwarding tables and fixed lists above the width

Run from `verification/cloud/lean4lean`. These commands read all
evidence. Neither invokes Rocq. The second also checks the pinned
LeanPort sources and runs negative controls.

```sh
export LEAN_ROOT=/workspace/leanport
python3 -B indexed/edge_pair.py
python3 -B indexed/edge_pair.py --lean-root "$LEAN_ROOT" --controls
```

[edge_pair.py](edge_pair.py) calls [compose_pair.py](compose_pair.py)
and the complete earlier review via [capacity_pair.py](capacity_pair.py).
Two fresh compilations per row used the separate toolchain extractions
and corresponding parent trees. Both used Rocq 9.3.1 with OCaml 5.5.2
on one host. Each row gives counts **per side**. All inherited objects
were checked against the pinned parent. Every final `rocq check -o`
included the recursive dependency closure.

| Pair | Base | Recompiled prefix | Objects | Libraries | Named queries | New modules | New queries |
|---|---|---|---:|---:|---:|---:|---:|
| [compose](COMPOSE.md) | linked | 21 seedrun files | 618 | 785 | 4,101 | 23 | 147 |
| [inside](DeepInside.v) | signal | 6 both files | 430 | 594 | 2,767 | 1 | 9 |
| [edge](DEEP-LISTS.md) | signal | 7 inside files | 435 | 599 | 2,809 | 5 | 42 |

All 198 new named queries closed under the global context. Matched
pairs agree on project objects and compiler logs. The recursive reports
contain no axioms, type-in-type, unsafe (co)fixpoints or assumed
positivity. Indices-not-mattering lists are unchanged from the prefixes,
with `eq_true`, `eq_dep` and `eq`, plus `Joint.WrappedRunPattern.pat`
for compose. Cumulative review covers **168 archives, 1,152 distinct
project objects, 960 indexed modules and 7,932 named queries**.
The 132 [extra examples](compose_examples.txt) are counted separately.

Both commands passed. The controls rejected 48 in-memory mutations.
The 26 older controls remain intact. The 22 additions test changed
completion flags, replay flags, missing or permuted queries, hashes
and transcript bytes. This validation is separate from the kernel runs.

The four `lean4lean-{compose,inside}[-reproduction]-v1.zip` files
store each original evidence directory, with ZIP and internal manifest
digests pinned. The two edge archives share one
`lean4lean-edge-pair-v1.json.xz` file. [pack](edge_pair.py) stores
both sets of exact UTF-8 logs and manifests with lossless compression.
Review restores the inner gzip containers in memory. The manifest
hashes cover the original log bytes after decompression. The reader
checks both manifest pins and the outer file pin. These formats reduce
disk writes. No historical archive was repacked.

To rebuild, start with a verified matching [policy pair](policy_pair.py)
tree, activate one installation in a clean shell, and give each
command an unused output path. Repeat with the reproduction tree
and installation. Set `LINKED_TREE` and `SIGNAL_TREE` to paths of the
corresponding full parent builds.

```sh
python3 -B indexed/compose_pair.py --lean-root "$LEAN_ROOT" --series compose \
  --build "$LINKED_TREE" "$FRESH_COMPOSE"
python3 -B indexed/compose_pair.py --lean-root "$LEAN_ROOT" --series inside \
  --build "$SIGNAL_TREE" "$FRESH_INSIDE"
python3 -B indexed/edge_pair.py --lean-root "$LEAN_ROOT" \
  --build "$SIGNAL_TREE" "$FRESH_EDGE"
```

The exact compile and kernel commands and per-run timings are in
each `result.json`. Review with `--lean-root` checks the supplied
LeanPort source bytes. It does not certify upstream correspondence.
Keep `full_port_complete=false` and `proof_acceptance=false`.

## Linked programs, composition and simultaneous optima

Run from `verification/cloud/lean4lean`. Both commands validate the
evidence without running Rocq. The second also checks the LeanPort
source bytes and exercises rejection controls.

```sh
export LEAN_ROOT=/workspace/leanport
python3 -B indexed/capacity_pair.py
python3 -B indexed/capacity_pair.py --lean-root "$LEAN_ROOT" --controls
```

Both reviews passed. With the LeanPort source supplied, 14 negative
controls were rejected without outer digest pins and another 12 after
the digest checks. The controls changed in-memory data only.

[capacity_pair.py](capacity_pair.py) calls [seed_pair.py](seed_pair.py),
which first calls the historical [policy_pair.py](policy_pair.py).
[Layers](layers.py) checks the pinned parent inventory and stages
verified objects without recompiling the parent. Every extension
compiles into a fresh directory. The final recursive check includes
all source targets, including inherited objects. The capacity run
recompiles the 21 seedrun modules against the same linked parent.
Their source, object and compiler digests must agree on each side.

| Pair | Parent | Project objects | Libraries | Named queries | Added modules | Added queries |
|---|---|---:|---:|---:|---:|---:|
| [both](SIMULTANEOUS.md) | signal | 429 | 593 | 2,758 | 6 | 47 |
| [seedrun](SeedPublic.v) | linked | 595 | 762 | 3,954 | 21 | 119 |
| [capacity](SeedAttain.v) | linked | 607 | 774 | 4,023 | 12 | 69 |
| [doubling](doubling/Doubling.v) | LeanPort only | 10 | 174 | 16 | 1 | 16 |

Each row describes **one side of a pair**. Added columns count each
new claim once in this order. [Doubling](doubling.py) isolates a
single new proof over the pinned LeanPort objects, importing no
earlier research module. Its recursive kernel check reaches nine
LeanPort libraries and the new file. The record includes the
checked object hashes, exact commands, compressed transcripts and
all named queries.

In total, 40 new modules and 251 named queries bring the reviewed
union to **162 archives, 1,123 project objects, 931 indexed modules
and 7,734 named queries**. The inventory includes six early pairs
checked on the way to `observe`. Supplementary examples and
historic helper probes stay outside the union. Both local
installations report all the new queries closed under the global
context, matching object hashes and no axioms, type-in-type, unsafe
(co)fixpoints or assumed positivity. Indices-not-mattering reports
contain `eq_true`, `eq_dep` and `eq`, plus `Joint.WrappedRunPattern.pat`
in the two linked extensions. Both status flags remain false.

### Rebuilding

Supply paths to verified parents and **fresh, absent** destinations.
Source the first cached environment with `. /tmp/sid/env` and repeat
in a fresh shell with `. /tmp/toolchain-v1/env` and the reproduction
parents. Check that these toolchains, paths and RAM storage are still
available. The original builds used the following naming convention,
with `-reproduction` inserted before `-v1` for the second side.

```sh
export LEAN_ROOT=/workspace/leanport
export LINKED=/dev/shm/lean4lean-linked-v1
export SIGNAL=/dev/shm/lean4lean-signal-v1
# Set WORK to a writable directory with enough space.
python3 -B indexed/seed_pair.py --lean-root "$LEAN_ROOT" \
  --series both --build "$SIGNAL" "$WORK/both-new"
python3 -B indexed/seed_pair.py --lean-root "$LEAN_ROOT" \
  --series seedrun --build "$LINKED" "$WORK/seedrun-new"
python3 -B indexed/capacity_pair.py --lean-root "$LEAN_ROOT" \
  --build "$LINKED" "$WORK/capacity-new"
python3 -B indexed/doubling.py "$LINKED" "$WORK/doubling-new"
```

The direct doubling and generated-example scripts require an
original pinned linked tree. A fresh path can change kernel hashes
and times. Compare the doubling object and summary with the committed
records. Recheck actual files each time. The two cached installations
are reproductions on one host, using the same kernel implementation.

The initial clean build under the unused name `seeds` stopped before
kernel checking on both sides. The module list put `SeedRetain`
before its import `SeedEqual`. The local development tree already
contained that object. Correcting the build order and starting in new
directories fixed the failure. The failed trees and logs were left
in RAM storage and are excluded from the archive count.

### Finite experiments

```sh
node indexed/seedcalls.mjs --check
node indexed/doubling/rounds.mjs
python3 -B indexed/seed_examples.py "$LINKED" "$WORK/seed-examples-new"
```

The last command reruns the generator, checks its output digest and
compiles the examples and fresh assumption queries. It runs recursive
`rocq check -o` over the generated module. Both runs closed all 179
examples and reached 174 libraries with matching objects. See the
[two recorded summaries](seed_examples.txt). The JavaScript
comparisons and prediction-only controls are described in
[SEEDS.md](SEEDS.md). They are distinct from Rocq proofs.

The supplementary variable composition example uses the same
LeanPort-only dependencies. For each installation and corresponding
pinned linked parent, run from the same directory as above.

```sh
node indexed/doubling/fanout.mjs
mkdir "$WORK/fanout"
cp indexed/doubling/Fanout.v "$WORK/fanout/"
(
  cd "$WORK/fanout"
  rocq compile -q -noglob -Q "$LINKED/LeanPort" LeanPort Fanout.v
  rocq check -o -Q "$LINKED/LeanPort" LeanPort Fanout
  sha256sum Fanout.v Fanout.vo
)
```

[Fanout.v](doubling/Fanout.v) checks only admission and typing at
fuel 2 and the two WHNF outcomes at fuel 3. The 128,340 predicted
continuations and the numerical search in [fanout.mjs](doubling/fanout.mjs)
are separate experimental results. The four finite checks are
outside the main archive count. Compare their
[recorded summaries](doubling/fanout.txt).

## Linked computation, collapse and height

Run from `verification/cloud/lean4lean`. The four extensions below
retain the earlier archives. The first command reviews the committed
records offline. The second also checks the LeanPort source bytes and
tests rejection of in-memory changes.

```sh
export LEAN_ROOT=/workspace/leanport
python3 -B indexed/policy_pair.py
python3 -B indexed/policy_pair.py --lean-root "$LEAN_ROOT" --controls
```

[policy_pair.py](policy_pair.py) calls [triple_pair.py](triple_pair.py)
first. It checks the four new pairs against their parent pins and
previous results with overlapping modules. It checks the recorded
command plans, source and object digests, compiler and kernel logs,
assumption inventories, kernel summaries and both false status flags.
Both reviews passed. The inner verifier rejected all 28 negative
controls with the outer manifest digests removed. These commands
do not run Rocq.

| Series | Parent | Project objects | With dependencies | Named queries | New modules | New queries |
|---|---|---:|---:|---:|---:|---:|
| [policy](LINKED.md) | cells | 612 | 779 | 4,046 | 14 | 65 |
| [ridge](RANGE.md) | marker | 414 | 578 | 2,651 | 21 | 124 |
| [linked](LinkedRun.v) | cells | 574 | 741 | 3,835 | 6 | 22 |
| [signal](SIGNAL-HEIGHT.md) | marker | 423 | 587 | 2,711 | 7 | 36 |

The last two columns count distinct additions to the historical
union in this order. The cumulative inventory is **154 archives**,
**1,083 project objects**, **891 indexed modules** and **7,483 named
queries**. This includes six earlier pairs verified on the way to
`observe`. The four new pairs add 48 modules and 247 named reports.
Each of the eight builds recompiled its specified extension list
and ran recursive kernel checking over **every** target in the
resulting tree. Every named query closed under the global context.

The two installations produced matching project objects and
compiler transcripts in each pair. The parent and kernel transcript
digests differ. Summaries report no axioms, type-in-type, unsafe
(co)fixpoints or assumed positivity. The indices-not-mattering
entries are `eq_true`, `eq_dep` and `eq`, plus
`Joint.WrappedRunPattern.pat` in the cells descendants.
Both installations used the same kernel implementation. These are
reproductions on one host. Neither the separate full-port audit nor
the 195-target run was resumed.

### Fresh builds and supplementary queries

After verification of a cached parent, supply that parent object
tree (including its evidence and kernel transcript) and a new path.

```sh
python3 -B indexed/policy_pair.py --lean-root "$LEAN_ROOT" \
  --series linked --build "$WORK/cells-v1" "$WORK/linked-new"
```

Change series and parent together using the table. Repeat with the
other installation and parent. The current environment had about
31 MiB of overlay space free at entry. The new build trees used
`/dev/shm/lean4lean-SERIES[-reproduction]-v1` with separate
logs next to each. Only verified evidence was copied back to Git.
A RAM-backed tree can disappear on restart. Never reuse the same
output path. These runs used the two cached toolchains and the
pinned `cells` and `marker` parents, with fresh checks of actual
files. A new build compares against the recorded side. Timings,
parent hashes and path-sensitive kernel hashes need not repeat.

[policy_assumptions.py](policy_assumptions.py) also reopens the
pinned trees and compiles fresh `Print Assumptions` queries for all
**255** theorem, lemma and corollary declarations in these 48 files.
This separate check needs the original corresponding object tree
and verifies its manifest pin and files. It adds individual reports
for four helpers in `FlatLoud`, three in `PolicyHead` and one in
`PolicyCore`. The 255 direct checks on each installation all closed.
The eight supplementary reports are outside the cumulative count.

```sh
for series in policy ridge linked signal; do
  python3 -B indexed/policy_assumptions.py "$series" \
    "/dev/shm/lean4lean-$series-v1"
done
```

Run in each installation's environment with the corresponding path,
inserting `-reproduction` before `-v1` for the second installation.
The generated source and standard output digests matched by series.
Compare the two logs to the [recorded summaries](policy_assumptions.txt).
The source-level JavaScript controls run separately.

```sh
for test in policytrace ridge flat signalheight; do
  node "indexed/$test.mjs" --check
done
```

[LINKED.md](LINKED.md) describes how to compile the additional finite
examples generated by `policytrace.mjs --emit`. The example checks
are separate from the theorem inventories.

## Current review of calls, computation and collapse

Run in `verification/cloud/lean4lean`. A source checkout is optional
for offline review. With `--lean-root` the driver also checks the
LeanPort source bytes.

```sh
export LEAN_ROOT=/workspace/leanport
python3 -B indexed/triple_pair.py
python3 -B indexed/triple_pair.py --lean-root "$LEAN_ROOT" --controls
```

[triple_pair.py](triple_pair.py) calls [lock_pair.py](lock_pair.py)
and then verifies the four new pairs. It checks recorded commands,
compiler and kernel log digests, closure inventories, named
assumption queries, source and object hashes, parent records and
the two false completion flags. Overlapping modules must match their
earlier siblings. The second command also tests seven in-memory
changes per new pair without relying on the outer digest. Neither
review command runs Rocq. Both reviews passed after `31a1395bb`.
All 28 in-memory changes were rejected.

The cumulative review covers **146 archives**, **1,035 distinct
project objects**, **843 indexed modules** and **7,236 named
queries**. This counts the six earlier pairs verified en route to
`observe` by `joint_pair.verify`. The table shows each recursive
closure once. The last two columns count additions to the union.

| Pair | Parent | Objects | With dependencies | Queries | New modules | New queries |
|---|---|---:|---:|---:|---:|---:|
| [spines](SPINES.md) | cells | 598 | 765 | 3,981 | 16 | 93 |
| [triples](TRIPLES.md) | marker | 380 | 544 | 2,457 | 15 | 61 |
| [wordflow](WORDTRACE.md) | cells | 574 | 741 | 3,836 | 4 | 18 |
| [ceiling](DEPTH.md) | marker | 388 | 552 | 2,502 | 8 | 45 |

Each pair was built from two separately checked parents. The
corresponding compiler outputs and objects agree. The parents and
kernel transcripts have different hashes. Each run recursively
checked all project targets including the parent dependencies.
The 217 new named reports closed under the global context.
The summaries report no axioms, type-in-type, unsafe fixpoints or
assumed positivity. They list `eq_true`, `eq_dep` and `eq` as relying
on indices not mattering. The cells descendants additionally list
`Joint.WrappedRunPattern.pat` as in their parent. These are repetitions
of the same kernel implementation. They are separate from the full
port acceptance audit.

### Rebuilding

Use a reviewed parent object tree for the specified parent, including
its full `evidence` directory and kernel transcript. The archive in
Git contains the compact evidence, not the object tree. Use a fresh
output path for each run. For example, with a verified primary marker
tree at `$WORK/marker-v1` and Rocq on PATH, run

```sh
python3 -B indexed/triple_pair.py --lean-root "$LEAN_ROOT" \
  --series ceiling --build "$WORK/marker-v1" "$WORK/ceiling-new"
```

Change the series and parent together using the table above. Repeat
with the other extraction and reproduction parent. Do not overwrite
an earlier archive. The runs following `444ec812c` used the cached
`/tmp/sid/env` and `/tmp/toolchain-v1/env` installations, Rocq 9.3.1
and OCaml 5.5.2. The 32 GiB overlay initially had only 23 MiB free,
so the new compilations used fresh RAM-backed directories. The host
reported about 17 GiB of RAM, a 16 GiB cgroup, five visible CPUs,
four CPU equivalents and no swap. Four simultaneous kernel processes
left little headroom. Prefer one pair at a time here. A development
compilation of WordTrace was interrupted to reduce memory pressure.
Replacing a broad proof search with explicit existential witnesses
allowed the module to compile. No interrupted job counts as evidence.

### Independent controls

```sh
for test in spines wordtrace sidegame triples
do
  node "indexed/$test.mjs" --check || exit 1
done
```

With Node v24.22.3, emit the checker cases to a fresh temporary
directory. Set `TREE` to the absolute path of a verified cells or
bottom build. Repeat
in a different directory with the second installation.

```sh
cases=$(mktemp -d)
node indexed/spines.mjs --emit > "$cases/SpineCases.v"
node indexed/wordtrace.mjs --emit > "$cases/WordCases.v"
(
  set -e
  cd "$cases"
  for x in SpineCases WordCases
  do
    rocq compile -q -noglob -Q "$TREE/LeanPort" LeanPort -Q . Joint "$x.v"
    sha256sum "$x.v" "$x.vo"
  done
)
```

The generated source digests were
`f4599e98ed1e01c492204707d46cfb39a0bcc3796c437099b2e3dcdf758597d9`
and `b4f1793c457c128418b0d855beabd9ca68c4eefdbf6ff5f2279d96e688e6102f`
respectively. With the `Joint` root shown above the cells builds agreed on
`72bb226185634bf050262b5a7fdd9eb52cbd34342d3fddab45ac039d0ce060d6`
and `b162c891d9737eb46f0bac3f05059ca95039e9f530869108caee612068d9f3bf`.
An earlier control built `SpineCases` at the empty logical root,
so its object has a different name and digest. Compare objects
under the same logical root. The two suites cover 438 and 1,152
finite fuel rows. They are separate from the
named theorem totals. See the four linked notes for failures of
alternative rules and exact test domains.

---

## Earlier review including the last-disagreement proof

Run the two `lock_pair.py` commands in the next section. The latest
version also checks the `last` pair over the primary and reproduction
marker parents. It recompiles the 41 modules in `prune`, then
LastPath, LastPrice, LastSignal, LastReserve and LastTotal. See
[the lower bound](LOCK.md) and the separate finite controls with
`node indexed/lastprice.mjs --check`. Use `--series last` and a
verified marker object tree for the corresponding fresh build.

The latest union contains **138 archives**, **992 project objects**,
**800 indexed modules** and **7,019 named queries**. The review with
controls tests 35 altered records in memory. The two additional
recursive replays each cover 362 project libraries, 526 total
libraries and 2,371 queries. The 25 new queries closed under the
global context. The kernel summaries have the same three equality
inductives and no axioms or unsafe features reported, as for the
earlier marker runs. Together the five pairs add 37 modules and
183 named assumption checks since `7c4adbe4e`.

The following four-pair counts describe checkpoint `9618e80d4`.

## Named equality, exact escape and total-collapse bounds

From `verification/cloud/lean4lean`, review the current archives with

```sh
export LEAN_ROOT=/workspace/leanport
python3 -B indexed/lock_pair.py
python3 -B indexed/lock_pair.py --lean-root "$LEAN_ROOT" --controls
```

[lock_pair.py](lock_pair.py) calls the preceding review without
changing any historical record. The first command works offline.
The second also compares LeanPort source bytes with the pinned
checkout and exercises the inner verifier on 28 independent
in-memory corruptions. These commands review records, without
executing Rocq. The union now has **136 archives**, **987 distinct
project objects**, **795 indexed modules** and **6,994 named queries**.

| Series | Parent | Project objects | Libraries | Named queries | New modules | New queries |
|---|---|---:|---:|---:|---:|---:|
| named | cells | 582 | 749 | 3,888 | 15 | 85 |
| locked | marker | 347 | 511 | 2,299 | 9 | 37 |
| prune | marker | 357 | 521 | 2,346 | 7 | 32 |
| strict | marker | 361 | 525 | 2,375 | 1 | 4 |
| Added since `7c4adbe4e` | | | | | 32 | 158 |

The last two columns count new work once. Each row has a separate
reproduction. The named series recompiles reference. Locked
recompiles liftguard and eight route modules. Prune recompiles
optimal. Strict repeats prune and the three earlier PeakStatic
modules before proving the strict comparison. This ordering makes
the total upper bound independently checkable without the static
lower bounds. Overlapping modules are compared against earlier
extensions on the same parent, including their compiler logs.
Source, object and command inventories, distinct parent hashes,
distinct kernel logs and the eight new result digests are checked.

The eight fresh `rocq check -o` runs checked all project targets
recursively. All 158 new assumption queries closed under the global
context. The summaries report no axioms, type-in-type, unsafe
(co)fixpoints or assumed positivity. Under indices not mattering,
all list `eq_true`, `eq_dep` and `eq`. The named pair additionally
lists `Joint.WrappedRunPattern.pat`. The installations share the
same Rocq version and host. No claim of independent kernel
implementations is made. Both project acceptance flags stay false.

For a new build, pick the verified object tree in the parent column
and an unused directory. For example,

```sh
python3 -B indexed/lock_pair.py --series strict --lean-root "$LEAN_ROOT" \
  --build /workspace/scratch/marker-v1 /path/to/fresh-strict
```

Each series supports either parent extraction. Use `--series named`
with cells. The new builds ran in RAM because the overlay had only
about 21 MiB free at startup. Do not assume the temporary builds
survive. The parent trees were checked before use. An inactive,
unversioned `/workspace/scratch/twinhead-dev/.lia.cache` was
compressed with gzip to keep room for Git. Its uncompressed
SHA-256 was verified as
`82186f3c307eb9d34b7add81c3497093107016ef44c76e5e60262baba24097d8`.
It is outside the proof and audit inventories.

[CALLS](CALLS.md) records the emitted LeanPort examples and the
interrupted direct depth-32 computation. [LOCK](LOCK.md) describes
the two selector experiments and their limits. Neither JavaScript
results nor the separate finite examples are added to the count of
archived assumption queries.

## Selector spectrum and named calls

Run the combined review from `verification/cloud/lean4lean`.

```sh
export LEAN_ROOT=/workspace/leanport
python3 -B indexed/peak_pair.py --lean-root "$LEAN_ROOT" --controls
```

[peak_pair.py](peak_pair.py) invokes the earlier horizon review
unchanged. Across **128 archives** it checks **955 distinct project
objects**, **763 indexed modules** and **6,836 named queries**.
Omit `--lean-root` to review offline without comparing upstream
bytes. The inner reviewer with `--controls`
rejected all 28 independent changes to the four new primary records
in memory with the outer digest check omitted. It flips each status
flag, changes the parent digest, drops an object or named query,
or replaces the kernel command digest. Neither review mode reruns
the kernel.

| Pair | Rebuild from | Project objects | Libraries | Named queries | New modules | New queries |
|---|---|---:|---:|---:|---:|---:|
| routes | marker | 344 | 508 | 2,288 | 14 | 100 |
| peaks | marker | 363 | 527 | 2,406 | 19 | 118 |
| reference | cells | 567 | 734 | 3,803 | 12 | 72 |
| optimal | marker | 350 | 514 | 2,314 | 8 | 35 |
| Total added since `b3e630e8f` | | | | | 53 | 325 |

The last two columns count additions once. Routes recompiles
liftguard. Peaks recompiles routes. Reference recompiles bottom.
Optimal recompiles 26 earlier modules and adds eight.
The reviewer pins the eight manifests, compares source and object
digests and compiler logs on their overlaps with earlier extensions,
and verifies the two sides against distinct parent records. The eight
fresh builds used the existing [extension driver](extend.py).
All 325 additional named queries closed under the global context.
Each recursive `rocq check -o` covered all project targets including
those inherited from the parent. The summaries report no axioms,
type-in-type, unsafe recursion or assumed positivity. The three marker
pairs list the standard equality inductives under indices not
mattering. The reference pair also lists `Joint.WrappedRunPattern.pat`.
Neither port flag was enabled.

To rebuild, select one row and use the corresponding verified parent
**tree** with objects. For example, start with the primary marker tree
and choose an unused target path.

```sh
python3 -B indexed/peak_pair.py --lean-root "$LEAN_ROOT" --series peaks \
  --build /workspace/scratch/marker-v1 /path/to/fresh-peaks
```

Use `--series routes` or `--series optimal` with marker or `--series reference` with
cells for the others. Both primary and reproduction parents are
supported. This run staged the eight build directories in RAM to
preserve disk for the archives and Git. Do not depend on those
temporary paths surviving. Budget for a full copy of the parent
objects across filesystems. [PEAK](PEAK.md) and
[REFERENCE](REFERENCE.md) give separate finite controls.
The first peaks preflight caught a module with no assumption queries.
All nine were added to SignalRouteBoard before both successful builds.
In the first negative-control run, the verifier rejected the changed
inventory but the test harness expected a different exception class.
The harness now checks the actual rejection reason for each change.

## History transport, original bottom and optimal crossing tests

```sh
export LEAN_ROOT=/workspace/leanport
python3 -B indexed/horizon_pair.py --lean-root "$LEAN_ROOT"
```

[horizon_pair.py](horizon_pair.py) runs the unmodified
[cell_pair.py](cell_pair.py) review first. The combined inventory
across **120 archives** has **902 distinct project objects**,
**710 indexed modules** and **6,511 distinct named queries**.
Omit `--lean-root` for offline review without an upstream byte
comparison. Both modes review existing evidence. Use `--build`
to run the compiler and recursive checker again.

| Series | Logs | Project libraries | With dependencies | Closed queries | New modules | New queries |
|---|---|---:|---:|---:|---:|---:|
| [Histories](HORIZON.md) and [equality paths](FLIP.md) | [horizon](../../evidence/lean4lean-horizon-v1/check.log) · [reproduction](../../evidence/lean4lean-horizon-reproduction-v1/check.log) | 544 | 711 | 3,663 | 36 | 194 |
| [Original bottom](BOTTOM.md) | [bottom](../../evidence/lean4lean-bottom-v1/check.log) · [reproduction](../../evidence/lean4lean-bottom-reproduction-v1/check.log) | 555 | 722 | 3,731 | 32 | 183 |
| [Critical crossing](GUARD.md) | [guard](../../evidence/lean4lean-guard-v1/check.log) · [reproduction](../../evidence/lean4lean-guard-reproduction-v1/check.log) | 323 | 487 | 2,160 | 7 | 45 |
| [Rank and zero cut](GUARD-RANK.md) | [liftguard](../../evidence/lean4lean-liftguard-v1/check.log) · [reproduction](../../evidence/lean4lean-liftguard-reproduction-v1/check.log) | 330 | 494 | 2,188 | 7 | 28 |
| Total added since `c34d41e6e` | | | | | 82 | 450 |

The first two pairs both extend cells. They recompile the 16 price
modules and share 15 further modules with 79 queries. The last two
columns count the shared additions once. Guard and liftguard both
extend marker, with the seven guard modules recompiled for liftguard.
All eight runs used [extend.py](extend.py) and recursive
`rocq check -o` on every project target, including inherited ones.
The reviewer pins each result and parent, verifies the transcripts
and compares objects and compiler logs, including overlaps between
extensions of the same parent. Kernel log digests may differ between
installations. The normalized results must agree.

As a negative control, each first-side manifest was loaded into
memory, then each of seven independent changes was tried with
the outer digest pin omitted. The reviewer rejected all 28 cases.
The changes flipped each of the three status flags, replaced the
parent digest, removed one object, removed one named query or
replaced the kernel command digest. No archived file was changed.

All 450 new queries closed under the global context. All eight
summaries show predicative Set, disabled rewrite rules and no axioms,
type-in-type, unsafe fixpoints or assumed positivity. All list
`eq_true`, `eq_dep` and `eq` under “Inductives relying on indices
not mattering”. The horizon and bottom pairs also list
`Joint.WrappedRunPattern.pat`. This is one host and two installations
of the same kernel. The full port and acceptance audits remain open.

### Reproduce from reviewed parent trees

Use a fresh destination per run. Build cells and marker from arity
as described below if the respective reviewed parent is absent.
Repeat for each toolchain with its own paths. All commands start in
`verification/cloud/lean4lean`.

```sh
for tag in horizon bottom guard liftguard; do
  parent="$WORK/cells"
  case "$tag" in guard|liftguard) parent="$WORK/marker" ;; esac
  python3 -B indexed/horizon_pair.py --lean-root "$LEAN_ROOT" \
    --series "$tag" --build "$parent" "$WORK/$tag" || exit 1
done
```

### Independent controls

The 47 JavaScript programs here include the arrow and next
experiments, plus 45 indexed scripts. Four new generators also
produced finite direct controls compiled with both installations.
The 211 horizon examples include a complete trace over 4,116
transitions. Flip has 31 examples. Bottom has 229 examples with
4,306 direct calls. Interleave has 63 examples. These generated
files are outside the recursive inventories. Guard and liftguard
use finite JavaScript searches. Use a fresh scratch directory and a reviewed
price tree for the generated examples.

```sh
for f in arrows/experiment.mjs next/experiment.mjs indexed/*.mjs; do
  node --check "$f" && node "$f" --check || exit 1
done
for tag in horizon flip bottom interleave; do
  node "indexed/$tag.mjs" --emit > "$SCRATCH/Test$tag.v" || exit 1
  rocq compile -q -Q "$PRICE/LeanPort" LeanPort -Q "$PRICE/Joint" Joint \
    "$SCRATCH/Test$tag.v" || exit 1
done
```

## Open programs, admission games and marker repairs

```sh
export LEAN_ROOT=/workspace/leanport
python3 -B indexed/cell_pair.py --lean-root "$LEAN_ROOT"
```

[cell_pair.py](cell_pair.py) extends the unmodified
[shape_pair.py](shape_pair.py). The union across **112 archives**
has **820 distinct project objects**, including **628 indexed modules**,
and **6,061 named assumption queries**. The optional upstream path
adds the LeanPort byte comparison. Omitting it runs offline archive
review. Neither mode recompiles proofs.

| Series | Logs | Project libraries | With dependencies | Closed queries | New modules | New queries |
|---|---|---:|---:|---:|---:|---:|
| [Marker repairs](MARKER.md) | [marker](../../evidence/lean4lean-marker-v1/check.log) · [reproduction](../../evidence/lean4lean-marker-reproduction-v1/check.log) | 316 | 480 | 2,115 | 6 | 43 |
| [Groups and fixed batches](GROUP.md) | [groups](../../evidence/lean4lean-groups-v1/check.log) · [reproduction](../../evidence/lean4lean-groups-reproduction-v1/check.log) | 456 | 623 | 3,141 | 12 | 85 |
| [Dependent cells](DEXEC.md) | [cells](../../evidence/lean4lean-cells-v1/check.log) · [reproduction](../../evidence/lean4lean-cells-reproduction-v1/check.log) | 492 | 659 | 3,383 | 48 | 327 |
| [Six-bit optimum](GroupSixLower.v) | [six](../../evidence/lean4lean-six-v1/check.log) · [reproduction](../../evidence/lean4lean-six-reproduction-v1/check.log) | 459 | 626 | 3,157 | 3 | 16 |
| [Shorter padding](SpillStrategy.v) | [spill](../../evidence/lean4lean-spill-v1/check.log) · [reproduction](../../evidence/lean4lean-spill-reproduction-v1/check.log) | 465 | 632 | 3,183 | 6 | 26 |
| [Arrow programs](ATOM.md) | [atom](../../evidence/lean4lean-atom-v1/check.log) · [reproduction](../../evidence/lean4lean-atom-reproduction-v1/check.log) | 503 | 670 | 3,447 | 11 | 64 |
| [Exact equality](AtomSharp.v) | [price](../../evidence/lean4lean-price-v1/check.log) · [reproduction](../../evidence/lean4lean-price-reproduction-v1/check.log) | 508 | 675 | 3,469 | 5 | 22 |
| Total added | | | | | 91 | 583 |

The additions count each module once since `7ee394439`. Marker extends
split. Groups and cells extend padding. Six extends groups and spill
extends six. Those five pairs each compile the entire ordered list of
indexed modules afresh from the two arity trees. Cells includes 19
DLeaf modules with 156 queries and 29 DExec modules with 171.

Atom extends cells with 11 further modules. Price starts from the
same cells parents, recompiles the same 11 and adds five. [extend.py](extend.py)
first reviews the complete parent tree and checks its source and
object digests. It stages the parent objects in a fresh directory,
using hard links if available, and compiles only new modules. The
parent's compiler transcripts remain in its original archive.
`base_record` pins the corresponding cells manifest. The extension
stores the combined source and object inventories. The driver checks
both trees again after the commands. The paired reviewer compares
compiler logs and objects across the two installations and verifies
the parent pins and all kernel transcripts. This saved space on a
filesystem with less than 300 MiB free. As a negative control,
changing any one of the parent digest, kernel transcript, object
digest or acceptance flag in a temporary atom replay caused the
extension review to fail.

All 583 additional queries closed under the global context. All
fourteen builds ran recursive `rocq check -o` on **every target**,
including inherited libraries. Each reports predicative Set, disabled
rewrite rules and no axioms, type-in-type, unsafe fixpoints or assumed
positivity. Under “Inductives relying on indices not mattering” all
list `eq_true`, `eq_dep` and `eq`. All except the two marker runs
also list `Joint.WrappedRunPattern.pat`. These are independent runs
of the same kernel implementation on a single host. Large kernel
checks were staggered and the elapsed times include pauses.

### Recompile

Use a reviewed [arity tree](../next/REPLAY.md) per installation and
fresh output directories. To reproduce the full ordinary program result,
first build cells and then price. A pre-existing reviewed cells build
with the same inputs also works as either extension's parent.

```sh
for tag in marker groups cells six spill atom price; do
  parent="$WORK/arity"
  if [ "$tag" = atom ] || [ "$tag" = price ]; then parent="$WORK/cells"; fi
  python3 -B indexed/cell_pair.py --lean-root "$LEAN_ROOT" \
    --series "$tag" --build "$parent" "$WORK/$tag" || exit 1
done
```

### Finite controls

The 41 Node programs passed with Node 24.22.3. The extra tail games
in [spill.mjs](spill.mjs) require `--tail`. Both toolchain
installations also compiled the generated 96 admission controls,
the four [dependent batches](DEXEC.md), the 121
[arrow-program controls](ATOM.md) containing 363 calls and
49 [equality controls](price.mjs) with 147 calls. Both the routine
and `--emit --deep` versions of the latter passed. These direct
computations and the JavaScript experiments are separate from the
recursive inventories. Use a fresh `SCRATCH` and a checked padding tree.

```sh
for f in arrows/experiment.mjs next/experiment.mjs indexed/*.mjs; do
  node --check "$f" && node "$f" --check || exit 1
done
node indexed/spill.mjs --check --tail
node indexed/group.mjs --emit > "$SCRATCH/GroupControl.v"
node indexed/atom.mjs --emit > "$SCRATCH/AtomControl.v"
node indexed/price.mjs --emit > "$SCRATCH/PriceControl.v"
cp indexed/DExecControls.v.in "$SCRATCH/DExecControls.v"
for test in GroupControl AtomControl DExecControls PriceControl; do
  rocq compile -q -Q "$WORK/padding/LeanPort" LeanPort \
    -Q "$WORK/padding/Joint" Joint "$SCRATCH/$test.v" || exit 1
done
```

`full_port_complete=false` and `proof_acceptance=false`. The
historical audits below are preserved.

## Tree motives, optimal padding and exact edit counts

```sh
export LEAN_ROOT=/workspace/leanport
python3 -B indexed/shape_pair.py --lean-root "$LEAN_ROOT"
```

[shape_pair.py](shape_pair.py) extends [level_pair.py](level_pair.py).
With the upstream tree it compares sources at the pinned revision.
Omit `--lean-root` for offline archive review. Both modes verify
the ordered module extensions, pinned manifests, compiler outputs,
recursive kernel logs and agreement of overlapping objects. Neither
mode recompiles proofs. Across **98 archives** the union comprises
**729 project objects** (192 baseline and 537 indexed) and **5,478
named assumption queries**.

| Series | Logs | Project libraries | With dependencies | Closed queries | New modules | New queries |
|---|---|---:|---:|---:|---:|---:|
| [Exact edits](SPLIT.md) | [split](../../evidence/lean4lean-split-v1/check.log) · [reproduction](../../evidence/lean4lean-split-reproduction-v1/check.log) | 310 | 474 | 2,072 | 4 | 37 |
| [Tree motives](SHAPE.md) | [shape](../../evidence/lean4lean-shape-v1/check.log) · [reproduction](../../evidence/lean4lean-shape-reproduction-v1/check.log) | 438 | 605 | 3,019 | 34 | 225 |
| [Admission game](SHAPE-AUDIT.md) | [word](../../evidence/lean4lean-word-v1/check.log) · [reproduction](../../evidence/lean4lean-word-reproduction-v1/check.log) | 440 | 607 | 3,035 | 2 | 16 |
| [Sharp padding](ShapePadGame.v) | [padding](../../evidence/lean4lean-padding-v1/check.log) · [reproduction](../../evidence/lean4lean-padding-reproduction-v1/check.log) | 444 | 611 | 3,056 | 4 | 21 |
| Total added | | | | | 44 | 299 |

The last two columns count additions since `b8f592811` once. The
split pair extends window. The shape pair extends motive and includes
`LevelNormalize` with eight queries already counted under compare.
Word and padding extend shape and word respectively. All 299 new
queries closed under the global context. All eight recursive
`rocq check -o` runs report predicative Set, disabled rewrite rules
and no axioms, type-in-type, unsafe fixpoints or assumed positivity.
All list `eq_true`, `eq_dep` and `eq` under “Inductives relying on
indices not mattering”. The six tree runs also list
`Joint.WrappedRunPattern.pat`.

To recompile, run the following for each installation with its own
[checked arity tree](../next/REPLAY.md) and fresh output paths.

```sh
for tag in split shape word padding; do
  python3 -B indexed/shape_pair.py --lean-root "$LEAN_ROOT" \
    --series "$tag" --build "$WORK/arity" "$WORK/$tag" || exit 1
  python3 -B indexed/check.py review "$WORK/$tag" --lean-root "$LEAN_ROOT" || exit 1
done
```

An initial attempt on each installation stopped at the driver's
source preflight. `ShapeBase` then had no assumption query. The
version above proves `extremes`, queries it and uses a fresh build
directory. Large recursive checks were staggered for memory.
Recorded elapsed times include contention and pauses.

### Independent finite tests

The 36 Node programs passed from a clean export using Node 24.22.3.
Both installations compiled and discharged the generated 46 public
inference controls and 68 direct admission controls. These individual
computations are outside the archive counts. Run with a fresh
`SCRATCH` and a completed `WORK/shape`.

```sh
for f in arrows/experiment.mjs next/experiment.mjs indexed/*.mjs; do
  node --check "$f" && node "$f" --check || exit 1
done
for f in shape audit; do
  node "indexed/$f.mjs" --emit > "$SCRATCH/Test$f.v" || exit 1
  rocq compile -q -Q "$WORK/shape/LeanPort" LeanPort \
    -Q "$WORK/shape/Joint" Joint "$SCRATCH/Test$f.v" || exit 1
done
```

See [the alpha traversal](SHAPE-ALPHA.md), [the sampled decision
trees](SHAPE-AUDIT.md) and [the support enumeration](SPLIT.md) for
scope. `full_port_complete=false` and `proof_acceptance=false`.

## Dependent checking, selector costs and public sort comparison

```sh
export LEAN_ROOT=/workspace/leanport
python3 -B indexed/level_pair.py --lean-root "$LEAN_ROOT"
```

[level_pair.py](level_pair.py) extends the 78-archive review below.
It checks twelve additional pinned manifests, ordered module lists,
compiler logs, the archived recursive kernel checks, and agreement
of overlapping objects. It also verifies the original digest of
[UniverseCompleteness](UniverseCompleteness.v) after undoing the
[documented header edits](COMPARISON.md). Omit `--lean-root` to
review offline. Neither review reruns the kernel.

The union across **90 archives** contains **685 distinct project
objects** (192 baseline and 493 indexed) and **5,179 distinct named
assumption queries**. Each row gives counts for one full recursive
check, repeated on the second toolchain. The last two columns count
additions since `0e97fc965` once across overlapping pairs.

| Series | Check logs | Project libraries | With dependencies | Closed queries | Added modules | Added queries |
|---|---|---:|---:|---:|---:|---:|
| [Support samples](SUPPORT.md) | [support](../../evidence/lean4lean-support-v1/check.log) · [reproduction](../../evidence/lean4lean-support-reproduction-v1/check.log) | 271 | 435 | 1,801 | 6 | 47 |
| [Penalty spectrum](PENALTY.md) | [ray](../../evidence/lean4lean-ray-v1/check.log) · [reproduction](../../evidence/lean4lean-ray-reproduction-v1/check.log) | 277 | 441 | 1,839 | 12 | 85 |
| [Dependent checking](MOTIVE-CHECK.md) | [motive](../../evidence/lean4lean-motive-v1/check.log) · [reproduction](../../evidence/lean4lean-motive-reproduction-v1/check.log) | 403 | 570 | 2,786 | 14 | 85 |
| [Hidden input](WINNER.md) | [winner](../../evidence/lean4lean-winner-v1/check.log) · [reproduction](../../evidence/lean4lean-winner-reproduction-v1/check.log) | 302 | 466 | 2,013 | 16 | 117 |
| [Comparison](COMPARISON.md) | [compare](../../evidence/lean4lean-compare-v1/check.log) · [reproduction](../../evidence/lean4lean-compare-reproduction-v1/check.log) | 294 | 458 | 1,978 | 10 | 81 |
| [Leading term](WINDOW.md) | [window](../../evidence/lean4lean-window-v1/check.log) · [reproduction](../../evidence/lean4lean-window-reproduction-v1/check.log) | 306 | 470 | 2,035 | 4 | 22 |
| Total added | | | | | 62 | 437 |

Of these 62 modules, one with 12 queries is the imported completeness
proof. The other 61 modules add 425 queries. All 437 closed. The
twelve recursive `rocq check -o` runs report predicative Set, disabled
rewrite rules, and no axioms, type-in-type, unsafe fixpoints or
assumed positivity. Each lists `eq_true`, `eq_dep` and `eq` under
“Inductives relying on indices not mattering”. Only the motive
pair also lists `Joint.WrappedRunPattern.pat` among these new runs.

To rebuild, use each installation and its own checked [arity tree](../next/REPLAY.md)
in turn. Give each series a fresh destination.

```sh
for tag in support ray motive winner compare window; do
  python3 -B indexed/level_pair.py --lean-root "$LEAN_ROOT" \
    --series "$tag" --build "$WORK/arity" "$WORK/$tag" || exit 1
  python3 -B indexed/check.py review "$WORK/$tag" --lean-root "$LEAN_ROOT" || exit 1
done
```

These independent tests ran from a clean source export with Node
24.22.3. All 33 passed.

```sh
for f in arrows/experiment.mjs next/experiment.mjs indexed/*.mjs; do
  node --check "$f" && node "$f" --check || exit 1
done
```

The [360 direct sort goals](COMPARISON.md) and
[1,304 tree-motive cases](MOTIVE-TREES.md) are separate finite
tests. The single-leaf case now has [all-fuel proofs](MOTIVE-CHECK.md).
Earlier checkpoints below retain their original scope. Both
`full_port_complete=false` and `proof_acceptance=false` remain in
force.

## Checking computed gates and deciding collapse from evaluations

```sh
export LEAN_ROOT=/workspace/leanport
python3 -B indexed/penalty_pair.py --lean-root "$LEAN_ROOT"
```

[penalty_pair.py](penalty_pair.py) extends the 66-archive review below
with 12 pinned manifests. It checks the ordered extensions, compares
the two builds of each series and checks the shared objects and logs.
Omit `--lean-root` for offline review. The union across **78 archives**
contains **623 distinct project objects** (192 baseline and 431 indexed)
and **4,742 distinct named assumption queries**. The review reads the
archives without executing Rocq.

Each row gives the inventory of one recursive `rocq check -o` run over
the entire project list and its dependencies. The reproduction repeats
it after a separate build. The last two columns count additions since
`f8602fcc9` once, excluding shared modules across series.

| Series | Check logs | Project libraries | With dependencies | Closed queries | New modules | New queries |
|---|---|---:|---:|---:|---:|---:|
| [Recognition](UNARY.md) | [unary](../../evidence/lean4lean-unary-v1/check.log) · [reproduction](../../evidence/lean4lean-unary-reproduction-v1/check.log) | 259 | 423 | 1,694 | 6 | 34 |
| [Neutral domains](NEUTRAL-DOMAIN.md) | [neutral](../../evidence/lean4lean-neutral-v1/check.log) · [reproduction](../../evidence/lean4lean-neutral-reproduction-v1/check.log) | 345 | 512 | 2,494 | 5 | 59 |
| [Hidden levels](BOTH-TOTAL.md) | [blind](../../evidence/lean4lean-blind-v1/check.log) · [reproduction](../../evidence/lean4lean-blind-reproduction-v1/check.log) | 276 | 440 | 1,824 | 16 | 117 |
| [Gate checking](GATE-CHECK.md) | [gates](../../evidence/lean4lean-gates-v1/check.log) · [reproduction](../../evidence/lean4lean-gates-reproduction-v1/check.log) | 389 | 556 | 2,701 | 15 | 98 |
| [Joint decision](JOINT-TOTAL.md) | [coupled](../../evidence/lean4lean-coupled-v1/check.log) · [reproduction](../../evidence/lean4lean-coupled-reproduction-v1/check.log) | 278 | 442 | 1,810 | 5 | 26 |
| [Penalty input](SPARSE-OPTIMUM.md) | [penalty](../../evidence/lean4lean-penalty-v1/check.log) · [reproduction](../../evidence/lean4lean-penalty-reproduction-v1/check.log) | 265 | 429 | 1,754 | 9 | 54 |
| Total added | | | | | 56 | 388 |

All 388 new queries closed. Each of the twelve checks reports
predicative Set, disabled rewrite rules and no axioms, type-in-type,
unsafe fixpoints or assumed positivity. All list `eq_true`, `eq_dep`
and `eq` under “Inductives relying on indices not mattering”. Among
these six pairs, only neutral and gates also list
`Joint.WrappedRunPattern.pat`.

For each toolchain and its checked [arity tree](../next/REPLAY.md),
recompile the indexed modules into fresh directories with

```sh
for tag in unary neutral blind gates coupled penalty; do
  python3 -B indexed/penalty_pair.py --lean-root "$LEAN_ROOT" \
    --series "$tag" --build "$WORK/arity" "$WORK/$tag" || exit 1
  python3 -B indexed/check.py review "$WORK/$tag" --lean-root "$LEAN_ROOT" || exit 1
done
```

The JavaScript loop below now covers 28 programs with Node 24.22.3.
The [102 direct gate controls](GATE-CHECK.md#controls-and-scope)
and [240 dependent-motive cases](MOTIVE.md) are separate finite tests
outside the archive counts. The general dependent-motive rule is open.
The historical audits and full-port correspondences remain separate.
`full_port_complete=false` and `proof_acceptance=false`.

## Computed indices, domain admission and hidden levels

```sh
export LEAN_ROOT=/workspace/leanport
python3 -B indexed/sync_pair.py --lean-root "$LEAN_ROOT"
```

[sync_pair.py](sync_pair.py) extends the 50-archive review below with
16 pinned manifests. Omit `--lean-root` for offline review. It checks
the parent and exact module order, compares the two builds in each
pair, and checks shared digests across series. The union across **66
archives** has **567 distinct project objects** (192 baseline, 375
indexed) and **4,354 distinct named assumption queries**. This counts
each shared item once. Reviewing manifests alone does not run Rocq.

Each row reports the inventory of **one** recursive `rocq check -o`
run. The reproduction repeated it from a separate build. The last two
columns give additions since `f95876e11`, excluding reused modules
such as `SwitchTyping` and `SwitchControl` in rigid.

| Series | Check logs | Project libraries | With dependencies | Closed queries | New modules | New queries |
|---|---|---:|---:|---:|---:|---:|
| [Adaptive height](HEIGHT.md) | [height](../../evidence/lean4lean-height-v1/check.log) · [reproduction](../../evidence/lean4lean-height-reproduction-v1/check.log) | 261 | 428 | 1,762 | 3 | 29 |
| [Zero faces](ZERO-FACE.md) | [face](../../evidence/lean4lean-face-v1/check.log) · [reproduction](../../evidence/lean4lean-face-reproduction-v1/check.log) | 234 | 398 | 1,533 | 5 | 36 |
| [Axis prefixes](AXIS-PREFIX.md) | [frontier](../../evidence/lean4lean-frontier-v1/check.log) · [reproduction](../../evidence/lean4lean-frontier-reproduction-v1/check.log) | 241 | 405 | 1,578 | 7 | 45 |
| [Domain admission](DOMAIN.md) | [domain](../../evidence/lean4lean-domain-v1/check.log) · [reproduction](../../evidence/lean4lean-domain-reproduction-v1/check.log) | 340 | 507 | 2,435 | 9 | 99 |
| [Guarded decisions](DECISION.md) | [decision](../../evidence/lean4lean-decision-v1/check.log) · [reproduction](../../evidence/lean4lean-decision-reproduction-v1/check.log) | 360 | 527 | 2,482 | 6 | 55 |
| [Guard typing](DECISION-TYPING.md) | [rigid](../../evidence/lean4lean-rigid-v1/check.log) · [reproduction](../../evidence/lean4lean-rigid-reproduction-v1/check.log) | 370 | 537 | 2,562 | 8 | 56 |
| [Computed indices](SYNC.md) | [sync](../../evidence/lean4lean-sync-v1/check.log) · [reproduction](../../evidence/lean4lean-sync-reproduction-v1/check.log) | 374 | 541 | 2,603 | 4 | 41 |
| [Hidden levels](HIDDEN.md) | [hidden](../../evidence/lean4lean-hidden-v1/check.log) · [reproduction](../../evidence/lean4lean-hidden-reproduction-v1/check.log) | 253 | 417 | 1,660 | 12 | 82 |
| Total added | | | | | 54 | 443 |

All new named queries closed. The kernel summaries report no axioms,
type-in-type, unsafe fixpoints or assumed positivity. Set is predicative
and rewrite rules are disabled. All list `eq_true`, `eq_dep` and `eq`
under “Inductives relying on indices not mattering”. Domain, decision,
rigid and sync also list `Joint.WrappedRunPattern.pat`. The reviewer
checks that distinction.

To recompile, choose a checked [arity tree](../next/REPLAY.md) and
fresh output directories. Use each of the two toolchain and arity
combinations described below. Check free disk and memory before
starting another series.

```sh
for tag in height face frontier domain decision rigid sync hidden; do
  python3 -B indexed/sync_pair.py --lean-root "$LEAN_ROOT" \
    --series "$tag" --build "$WORK/arity" "$WORK/$tag" || exit 1
  python3 -B indexed/check.py review "$WORK/$tag" --lean-root "$LEAN_ROOT" || exit 1
done
```

The JavaScript loop below covers 24 independent programs at this
checkpoint (Node 24.22.3). Their finite searches and controls are
experimental. The historical 195-target job and full-port audits
remain separate. `full_port_complete=false` and `proof_acceptance=false`.

## Mixed completion, rank one and adaptive queries

```sh
export LEAN_ROOT=/workspace/leanport
python3 -B indexed/joint_pair.py --lean-root "$LEAN_ROOT"
python3 -B next/series.py --lean-root "$LEAN_ROOT"
python3 -B dependent/review_all.py --git --lean-root "$LEAN_ROOT"
for f in arrows/experiment.mjs next/experiment.mjs indexed/*.mjs; do
  node --check "$f" && node "$f" --check || exit 1
done
```

[joint_pair.py](joint_pair.py) verifies **50 indexed archives**. Omit
`--lean-root` and `--git` for offline review. The prior reviewers and
archived records are unchanged. The new reviewer pins twelve more
manifests and checks the exact parent order and module suffix of each
new pair. It compares all shared source, compiler output and object
digests between builds using the same parent. For each pair, both
toolchain extractions must agree on the objects, compiler logs, named
queries, dependency inventory and kernel summary. The parent records,
timings and raw kernel log digests are separate. Review alone does
not recompile the sources or invoke the kernel.

| Fresh builds | Project libraries | With dependencies | Closed named queries |
|---|---:|---:|---:|
| [target](../../evidence/lean4lean-target-v1/check.log) and [reproduction](../../evidence/lean4lean-target-reproduction-v1/check.log) | 356 | 523 | 2,481 |
| [resume](../../evidence/lean4lean-resume-v1/check.log) and [reproduction](../../evidence/lean4lean-resume-reproduction-v1/check.log) | 331 | 498 | 2,336 |
| [joint](../../evidence/lean4lean-joint-v1/check.log) and [reproduction](../../evidence/lean4lean-joint-reproduction-v1/check.log) | 354 | 521 | 2,427 |
| [choice](../../evidence/lean4lean-choice-v1/check.log) and [reproduction](../../evidence/lean4lean-choice-reproduction-v1/check.log) | 411 | 578 | 2,938 |
| [adaptive](../../evidence/lean4lean-adaptive-v1/check.log) and [reproduction](../../evidence/lean4lean-adaptive-reproduction-v1/check.log) | 258 | 425 | 1,733 |
| [origin](../../evidence/lean4lean-origin-v1/check.log) and [reproduction](../../evidence/lean4lean-origin-reproduction-v1/check.log) | 229 | 393 | 1,497 |

Every fresh build invoked `rocq check -o` recursively over its entire
project list. Each named assumption query closed. The summaries report
no axioms, reliance on type-in-type, unsafe fixpoints or assumed
positivity. Set is predicative. Rewrite rules are disabled.

**Index reliance remains visible.** The target, resume, joint and
choice pairs include `Joint.WrappedRunPattern.pat` under “Inductives
relying on indices not mattering” alongside `eq_true`, `eq_dep` and
`eq`. Adaptive and origin contain only the three historical entries.
The reviewer checks the distinction. The repetitions share the same
host and kernel implementation.

| Added since `12ffb5d19` | Modules | Named queries |
|---|---:|---:|
| [Joint active rules and checks](COMPLETION.md) | 12 | 67 |
| [Independent prefix, residual and depth witnesses](COMPLETION.md) | 4 | 42 |
| [Mixed arrow choices](SWITCH.md) | 8 | 64 |
| [Resuming binder comparison](RESUME.md) | 6 | 44 |
| [Selector triples and adaptive queries](ADAPTIVE.md) | 13 | 76 |
| [Rank one and the origin condition](ORIGIN.md) | 2 | 19 |
| Total | 45 | 312 |

The indexed archive union now has **513 distinct project objects and
3,911 named queries**, counting shared items once. The objects include
192 baseline and 321 indexed modules. This union is drawn from
overlapping runs. Neither the historical 195-target job nor the
full-port acceptance audit is concluded here.
`full_port_complete=false` and `proof_acceptance=false`.

### Rebuilding the six new pairs

Start with a checked [arity tree](../next/REPLAY.md) and choose a
fresh directory per build. Repeat with the second toolchain extraction
and corresponding arity tree. The paths used here were `/tmp/sid/env`
and `/tmp/toolchain-v1/env` with `/tmp/arity-v1` and
`/tmp/arity-reproduction-v1` respectively. Scratch outputs under
`/workspace/scratch` used the series name plus `-v1` or
`-reproduction-v1`. Preserve existing directories. Stagger the
recursive checks to stay within the cgroup memory limit.

```sh
for tag in target resume joint choice adaptive origin; do
  python3 -B indexed/joint_pair.py --lean-root "$LEAN_ROOT" \
    --series "$tag" --build "$WORK/arity" "$WORK/$tag" || exit 1
  python3 -B indexed/check.py review "$WORK/$tag" --lean-root "$LEAN_ROOT" || exit 1
done
```

The independent JavaScript programs including `active.mjs`,
`twin-ray.mjs`, `adaptive.mjs` and `origin.mjs` use Node (24.22.3
here). Experimental result counts are separate from the theorem
queries. The earlier replay instructions follow.

## Mixed reduction, lazy hints and minimum level tests

```sh
export LEAN_ROOT=/workspace/leanport
python3 -B indexed/axis_pair.py --lean-root "$LEAN_ROOT"
python3 -B next/series.py --lean-root "$LEAN_ROOT"
python3 -B dependent/review_all.py --git --lean-root "$LEAN_ROOT"
node indexed/mixed.mjs --check
node indexed/rays.mjs --check
node indexed/shallow.mjs --check
```

[axis_pair.py](axis_pair.py) checks **38 indexed archives**, including
all the preceding pairs. It pins the ten new manifests and reuses the
previous pins and frozen validators. Each pair must match in compiled
object digests, ordered source inventories, compiler outputs and named
queries. Overlapping modules must also agree across builds from the
same parent. Parents, timings and raw kernel log digests are separate.
Omit `--lean-root` and `--git` for offline review. Reviewing archives
does not run the kernel. The three JavaScript programs are independent
experiments and make no contribution to the proof counts.

| Pair | Project libraries | With dependencies | Named queries |
|---|---:|---:|---:|
| [Twin](../../evidence/lean4lean-twin-v1/check.log) and [reproduction](../../evidence/lean4lean-twin-reproduction-v1/check.log) | 316 | 483 | 2,177 |
| [Hints](../../evidence/lean4lean-hints-v1/check.log) and [reproduction](../../evidence/lean4lean-hints-reproduction-v1/check.log) | 321 | 488 | 2,250 |
| [Mixed](../../evidence/lean4lean-mixed-v1/check.log) and [reproduction](../../evidence/lean4lean-mixed-reproduction-v1/check.log) | 314 | 481 | 2,099 |
| [Axis](../../evidence/lean4lean-axis-v1/check.log) and [reproduction](../../evidence/lean4lean-axis-reproduction-v1/check.log) | 247 | 414 | 1,665 |
| [Shallow](../../evidence/lean4lean-shallow-v1/check.log) and [reproduction](../../evidence/lean4lean-shallow-reproduction-v1/check.log) | 250 | 417 | 1,684 |

Each build started from its checked arity tree. The driver compiled
the selected modules and invoked `rocq check -o` recursively on all
listed project libraries. Every named assumption query reported a
closed global context. The summaries report no axioms, type-in-type,
unsafe fixpoints or assumed positivity. Set is predicative and rewrite
rules are disabled.

**Index reliance.** Both copies of Twin and Hints list
`Joint.WrappedRunPattern.pat` under “Inductives relying on indices not
mattering” alongside the historical `eq_true`, `eq_dep` and `eq`.
The other three new pairs list only those historical entries.
The reviewer checks this distinction. A closed assumption report
does not remove that kernel setting dependency.

| New work since the nested checkpoint | Modules | Named queries |
|---|---:|---:|
| [Dual indices and mixed reduction](MIXED.md) | 17 | 83 |
| [Active paths from wrapped programs](WRAPPED.md) | 6 | 57 |
| [Lazy comparison and admission](LAZY.md) | 10 | 106 |
| [Level tests, cut intervals and optimality](RAYS.md) | 12 | 68 |
| Total | 45 | 314 |

Counting shared items once gives **468 distinct project objects and
3,599 named queries**, including the 192-object arity baseline and
276 indexed modules. These are overlapping research builds. They
do not constitute a single combined replay or the full-port audit.
Both acceptance flags remain false.

### Reproduction

Use the [arity instructions](../next/REPLAY.md) and a fresh output
directory for every build. Repeat on the second parent and toolchain.

```sh
for tag in twin hints mixed axis shallow; do
  python3 -B indexed/axis_pair.py --lean-root "$LEAN_ROOT" \
    --series "$tag" --build "$WORK/arity" "$WORK/$tag"
  python3 -B indexed/check.py review "$WORK/$tag" --lean-root "$LEAN_ROOT"
done
```

An initial scratch selection named rays included HiddenProject because
of a comment in IndexedProject. Both builds stopped there on a missing
HiddenDecl import. They provide no evidence. The new axis builds used
actual module imports and clean destinations. No historical proof,
reviewer or manifest needed a change. Shallow extends that selection
by RaySmall, RayHalf and RayMinimum.

To extend the whole union, use the historical Bash example for 206
modules below. Set the tag tuple to
`('observe', 'probe', 'oracle', 'family', 'nested', 'twin', 'hints', 'mixed', 'axis', 'shallow')`
and change both count guards to 276. This gives a proposed order for
a new combined build. Each recorded pair has its own checked order.

---

## Nested computation and certified histories

Run the following from `verification/cloud/lean4lean`.

```sh
export LEAN_ROOT=/workspace/leanport
python3 -B indexed/nested_pair.py --lean-root "$LEAN_ROOT"
python3 -B next/series.py --lean-root "$LEAN_ROOT"
python3 -B dependent/review_all.py --git --lean-root "$LEAN_ROOT"
node indexed/nested.mjs --check
```

[nested_pair.py](nested_pair.py) checks **28 archives** including all
the pairs described below. It reuses the unchanged validators, verifies
the ordered source inventories, parent records and log digests, compares
both builds and checks all overlapping object digests and compiler logs.
Pure archive review does not run the kernel. For offline review omit
`--lean-root` and `--git`. The JavaScript command exercises a separate
untyped interpreter and its resource predictions.

| New pair | Project libraries | With dependencies | Named queries |
|---|---:|---:|---:|
| [Family](../../evidence/lean4lean-family-v1/check.log) and [reproduction](../../evidence/lean4lean-family-reproduction-v1/check.log) | 315 | 482 | 2,199 |
| [Nested](../../evidence/lean4lean-nested-v1/check.log) and [reproduction](../../evidence/lean4lean-nested-reproduction-v1/check.log) | 294 | 461 | 1,997 |

Both focused pairs started from the two arity parents on the same
host. The first builds 123 modules above arity, including 20 new
ones. The second builds 102 above arity, repeating twelve of those
twenty and adding five. In each of the four builds, every named
assumption query printed the closed-context response. The driver ran
`rocq check -o` recursively over every listed project library. The
safety summaries match the categories described below, including the
three entries relying on indices not mattering.

| New subject | Modules | Named queries |
|---|---:|---:|
| [Cancellation in certified histories](FAMILY.md) | 5 | 33 |
| [Admission with positive comparison budgets](POSITIVE.md) | 7 | 38 |
| [Dependent product recovery and its graph limit](PRODUCT.md) | 4 | 43 |
| [Nested public reductions](NESTED.md) | 9 | 54 |

These are 25 new modules with 168 named queries. Counting shared
objects and queries once across all archived indexed pairs yields
**423 project objects and 3,285 named assumption queries**. This
includes the arity baseline and all 231 indexed modules. These counts
refer to overlapping research replays. The two project acceptance
flags remain false.

### Rebuild and extend

Use clean destinations and the [arity parents](../next/REPLAY.md).
Repeat with the second toolchain and parent for the other build.

```sh
for tag in family nested; do
  python3 -B indexed/nested_pair.py --lean-root "$LEAN_ROOT" \
    --series "$tag" --build "$WORK/arity" "$WORK/$tag"
  python3 -B indexed/check.py review "$WORK/$tag" --lean-root "$LEAN_ROOT"
done
```

To extend all 231 modules in a future build, use the Bash example
in the historical section below with the tuple
`('observe', 'probe', 'oracle', 'family', 'nested')` and change both
206 checks to 231. Each pair above has its own manifest order.

### Supplemental controls

[PositiveTrial](tests/PositiveTrial.v) demonstrates the lazy-delta
gap. [MixedTrial](tests/MixedTrial.v) demonstrates a second recursor
both discarded and reached in an actual seven-action stream. Each
was compiled and recursively checked in a separate scratch tree,
with 411 and 412 libraries respectively. Their results are
outside the pinned evidence and contribute nothing to the union
counts. The commands below assume trees built with the same toolchain
and parent, including the earlier observation build.

```sh
set -e
for name in PositiveTrial MixedTrial; do
  dest=$(mktemp -d)
  if [ "$name" = PositiveTrial ]; then
    cp -r "$WORK/observe/LeanPort" "$WORK/observe/Joint" "$dest/"
    cp "$WORK/family/Joint"/Positive*.vo "$dest/Joint/"
  else
    cp -r "$WORK/nested/LeanPort" "$WORK/nested/Joint" "$dest/"
  fi
  cp "indexed/tests/$name.v" "$dest/"
  (
    cd "$dest"
    rocq compile -Q LeanPort LeanPort -Q Joint Joint "$name.v"
    rocq check -o -Q LeanPort LeanPort -Q Joint Joint "$name"
  )
done
```

## Earlier observation replays

Run the following from `verification/cloud/lean4lean`.

```sh
export LEAN_ROOT=/workspace/leanport
python3 -B indexed/observe_pair.py --lean-root "$LEAN_ROOT"
python3 -B next/series.py --lean-root "$LEAN_ROOT"
python3 -B dependent/review_all.py --git --lean-root "$LEAN_ROOT"
```

[observe_pair.py](observe_pair.py) pins the latest six records, imports
the earlier pins and checks 24 indexed archives in all. Seven cumulative
pairs extend the same two arity parents. Five other pairs overlap them.
Each review checks parent manifests, sources, commands, logged kernel
summaries and named assumption responses. Matching builds must have
identical project object digests and compiler outputs. Common files must
also match between the focused and cumulative builds on each parent.
Timings, parent records and path-dependent kernel logs are separate.
Review alone does not run Rocq. Omit `--lean-root` and `--git` for offline
review. The earlier instructions below still apply to their original
records.

| Pair | Project libraries | With dependencies | Named queries |
|---|---:|---:|---:|
| [Conversion and machine](../../evidence/lean4lean-convert-v1/check.log) and [second build](../../evidence/lean4lean-convert-reproduction-v1/check.log) | 365 | 532 | 2,907 |
| [Exposure](../../evidence/lean4lean-expose-v1/check.log) and [second build](../../evidence/lean4lean-expose-reproduction-v1/check.log) | 267 | 434 | 1,793 |
| [Escape cap](../../evidence/lean4lean-cap-v1/check.log) and [second build](../../evidence/lean4lean-cap-reproduction-v1/check.log) | 196 | 360 | 1,199 |
| [Observation and admission](../../evidence/lean4lean-observe-v1/check.log) and [second build](../../evidence/lean4lean-observe-reproduction-v1/check.log) | 390 | 557 | 3,060 |
| [One addition and open iota](../../evidence/lean4lean-probe-v1/check.log) and [second build](../../evidence/lean4lean-probe-reproduction-v1/check.log) | 279 | 446 | 1,906 |
| [Decision and oracle lower bound](../../evidence/lean4lean-oracle-v1/check.log) and [second build](../../evidence/lean4lean-oracle-reproduction-v1/check.log) | 231 | 395 | 1,518 |

The [conversion](CONVERT.md) pair extends the 141 rank modules to 173,
including ZeroFuel, the guard and signal results, admission thresholds
and the head machine. The focused exposure and escape-cap pairs added
four and one distinct modules respectively. These three pairs were
recovered from completed scratch builds and checked against their
original parent trees. [convert_pair.py](convert_pair.py) verifies that
intermediate checkpoint of 370 distinct objects and 2,933 named queries.

The observation pair rebuilds all 178 modules above arity from that
checkpoint plus 20 new modules covering [automatic admission](AUTO.md),
[active computation](IOTARUN.md), [typed iota](TYPEDIOTA.md) and
[sort observations](CUTVIEW.md). The probe pair builds 87 modules above
arity including two new [one-addition proofs](PROBE.md) and four
[open-index proofs](OPENIOTA.md). The oracle pair builds 39 modules
above arity, repeats both one-addition proofs and adds the decision
procedure and lower bound. Together these three pairs cover **398
distinct project objects and 3,117 distinct named assumption queries**,
including the 192 arity objects. This is a union of overlapping checks.
There are 28 new modules with 184 named queries since the intermediate
checkpoint.

The six new builds used two local extractions of the same toolchain.
Each started from a checked arity parent. After compiling each listed
module in order, the driver ran `rocq check -o` on every project library
in that build and validated its recursive log. All probes printed the
closed-context answer. The summaries have the same safety categories
described below. Both acceptance flags are false.

To reproduce, first follow the [arity instructions](../next/REPLAY.md).
Choose fresh destinations for each run. Repeat with the other parent
and toolchain for paired evidence.

```sh
for tag in observe probe oracle; do
  python3 -B indexed/observe_pair.py --lean-root "$LEAN_ROOT" \
    --series "$tag" --build "$WORK/arity" "$WORK/$tag"
done
for tag in convert expose cap; do
  python3 -B indexed/convert_pair.py --lean-root "$LEAN_ROOT" \
    --series "$tag" --build "$WORK/arity" "$WORK/$tag"
done
```

To extend all 206 modules in a single fresh build, use the following in
Bash after reviewing the pins. Append the new module after `"${prior[@]}"`.
The combined order is a proposed next build. The checked records above
use separate orders.

```bash
mapfile -t prior < <(python3 - <<'PY'
import json
from pathlib import Path
seen = set()
for tag in ('observe', 'probe', 'oracle'):
    path = Path(f'../evidence/lean4lean-{tag}-v1/result.json')
    for module in json.loads(path.read_bytes())['modules']:
        if module not in seen:
            print(module)
            seen.add(module)
assert len(seen) == 206
PY
)
test "${#prior[@]}" -eq 206 &&
python3 -B indexed/check.py build "$WORK/arity" "$WORK/next" \
  "${prior[@]}" Candidate --lean-root "$LEAN_ROOT"
```

Additional JavaScript checks complement the independent runs below.

```sh
node indexed/guards.mjs --check
node indexed/signal.mjs --check
node indexed/probes.mjs --check
```

The four finite checker trials also completed a separate recursive
check in a scratch copy of the conversion tree. It has no pinned
manifest and contributes no libraries or queries to the counts above.

## Earlier rank and zero replays

```sh
export LEAN_ROOT=/workspace/leanport
python3 -B indexed/rank_pair.py --lean-root "$LEAN_ROOT"
python3 -B indexed/zero_pair.py --lean-root "$LEAN_ROOT"
python3 -B next/series.py --lean-root "$LEAN_ROOT"
python3 -B dependent/review_all.py --git --lean-root "$LEAN_ROOT"
```

The first command verifies all ten pinned records below, their parent
records, source inventories and compressed logs. It checks all five pairs
and the unchanged prefixes of the later builds. Use `indexed/pair.py`
for the first pair alone, `indexed/limit_pair.py` for two pairs,
`indexed/composition_pair.py` for three pairs and
`indexed/independent_pair.py` for four pairs. Omit `--lean-root` and
`--git` for offline checks without the external checkout. Review does not invoke
the kernel. The other commands cover the earlier research series.

| Record | Project libraries | With dependencies | Named queries |
|---|---:|---:|---:|
| [Arity baseline](../../evidence/lean4lean-arity-v1/check.log) | 192 | 356 | 1,157 |
| [Indexed](../../evidence/lean4lean-indexed-v1/check.log) and [second build](../../evidence/lean4lean-indexed-reproduction-v1/check.log) | 225 | 389 | 1,448 |
| [Shared universe](../../evidence/lean4lean-limit-v1/check.log) and [second build](../../evidence/lean4lean-limit-reproduction-v1/check.log) | 242 | 406 | 1,589 |
| [Composition and machine](../../evidence/lean4lean-composition-v1/check.log) and [second build](../../evidence/lean4lean-composition-reproduction-v1/check.log) | 265 | 429 | 1,885 |
| [Independent universes and executable fragments](../../evidence/lean4lean-independent-v1/check.log) and [second build](../../evidence/lean4lean-independent-reproduction-v1/check.log) | 298 | 465 | 2,250 |
| [Shared ranks, CNF, reader and admission](../../evidence/lean4lean-rank-v1/check.log) and [second build](../../evidence/lean4lean-rank-reproduction-v1/check.log) | 333 | 500 | 2,595 |

The separate [zero comparison](../../evidence/lean4lean-zero-v1/check.log)
and [second build](../../evidence/lean4lean-zero-reproduction-v1/check.log)
each contain 193 project libraries, 357 with dependencies and 1,176
queries. The second command verifies this pair. It branches directly
from the same arity parents. Its sole additional project module is
[ZeroFuel](ZeroFuel.v), with 19 queries. Counting the common baseline
once gives 334 distinct project libraries and 2,614 queries across
the rank and zero pairs. These are overlapping replays.

The table gives cumulative counts. The independent universes pair added 33
project libraries, `Stdlib.Sorting.Permutation`, `Stdlib.Lists.ListDec`
and `Stdlib.Lists.Finite`. Each pair compares all project object
digests and compiler output. Invocation times, the parent manifest
and path-dependent kernel logs are recorded separately.
The 141 modules above arity contribute 1,438 named `Print Assumptions`
queries, including 345 in the last 35 modules.
Each compilation log must consist exactly of the expected number
of closed-context answers. The counts refer to assumption queries. A query can name a definition.

| Addition since the independent universes pair | New modules | New named queries |
|---|---:|---:|
| [Shared levels, spectra and optimal bounds](SHARED.md) | 13 | 110 |
| [Boolean satisfiability reduction](CNF.md) | 2 | 29 |
| [Readable beta paths and empty tests](ReadSubEmpty.v) | 5 | 24 |
| [Mixed admission, typing and alias chains](BodyStream.v) | 9 | 50 |
| [Projection programs, comparison and diagonal](DiscardDiagonal.v) | 6 | 132 |

| Addition since the composition pair | New modules | New named queries |
|---|---:|---:|
| [Independent recursor arities](INDEPENDENT.md) | 11 | 101 |
| [Declaration histories](PrefixMatchStream.v) | 9 | 66 |
| [Identity applications](TreeCheckProgram.v) | 3 | 127 |
| [Open calls at arbitrary levels](CrossRead.v) | 10 | 71 |

## Rebuild and check recursively

First produce the arity tree following the [previous replay guide](../next/REPLAY.md).
Keep its `WORK` and `LEAN_ROOT`. Use an unused destination.

```sh
python3 -B indexed/rank_pair.py --lean-root "$LEAN_ROOT" \
  --build "$WORK/arity" "$WORK/rank"
python3 -B indexed/check.py review "$WORK/rank" --lean-root "$LEAN_ROOT"
python3 -B indexed/zero_pair.py --lean-root "$LEAN_ROOT" \
  --build "$WORK/arity" "$WORK/zero"
python3 -B indexed/check.py review "$WORK/zero" --lean-root "$LEAN_ROOT"
```

[check.py](check.py) verifies the earlier tree, copies the 192 pinned
sources and objects, and recompiles all 141 indexed modules in manifest
order. It then invokes `rocq check -o` on all 333 project libraries
with their recursive dependencies. The second command also verifies
the local files against the resulting hashes. The paired driver
compares the result with the archived reference.

The summaries preserve predicative Set, no rewrite rules, no reported
axioms, no reliance on type-in-type, no unsafe fixpoints and no assumed
positivity. Rocq lists `Corelib.Init.Datatypes.eq_true`,
`Stdlib.Logic.EqdepFacts.eq_dep` and `Corelib.Init.Logic.eq` in the
category for indices not mattering. These entries remain in the logs.
The checks concern the indicated research judgments. Both project
acceptance flags stay false.

## Independent runs

```sh
node arrows/experiment.mjs --check
node next/experiment.mjs --check
node indexed/experiment.mjs --check
node indexed/orbit.mjs --check
node indexed/context.mjs --check
node indexed/independent.mjs --check
node indexed/shared.mjs --check
node indexed/cnf.mjs --check
```

Node 24.22.3 was used. Omit `--check` for details. These experiments
are separate from the Rocq proofs and do not generate their inputs.

Run the four finite public-checker tests in a new directory outside
the reviewed tree. The open trial reports `(556, 0)` and `(411, 0)` for
one and two parameters. The projection trial checks 512 ordered
comparisons and the divergent control, with two closed answers.
The binder trial reports `(480, [])` and `(240, [])`, followed by a
closed answer for the concrete alias example. The deep trial reports
`(240, [])` and two closed answers. These VM computations
are separate from the archived proof replay.

```sh
TRIAL=$(mktemp -d)
cp indexed/tests/*.v "$TRIAL/"
cp -r "$WORK/rank/LeanPort" "$WORK/rank/Joint" "$TRIAL/"
cp "$WORK/zero/Joint/ZeroFuel.vo" "$TRIAL/Joint/"
(
  set -e
  cd "$TRIAL"
  for test in OpenTrial DiscardTrial BodyTrial DeepTrial; do
    rocq compile -Q LeanPort LeanPort -Q Joint Joint "$test.v"
  done
  rocq check -o -Q LeanPort LeanPort -Q Joint Joint \
    OpenTrial DiscardTrial BodyTrial DeepTrial
)
```

This additional recursive check passed over 409 libraries on the
combined trial copy, with no reported axioms, unsafe fixpoints,
assumed positivity or reliance on type-in-type. It checks definitions
and finite example proofs. The displayed `Eval vm_compute` results
come from compilation. This extra check has no pinned manifest and
its library count overlaps the two paired builds.

## Audit recovery

Two preliminary builds through the 139th indexed module completed
recursive checking, but the archive validator rejected the name
`Joint.Discard.term`. Rocq reports the declaration as an inductive.
The frozen verifier matches named queries against constants. The
new proof source now queries the generated elimination principle
`Joint.Discard.term_ind`. The kernel still checks the inductive and its
positivity. Two additional builds started with the old query were
stopped before completion. No preliminary build is an archived pass.

The paired rank replay used fresh directories and the original verifier
and included both CNF modules. A future assumption query should name
a constant present in the kernel log. Keep the historical validators
and evidence intact.

## Add a proof without altering the earlier evidence

Place a new module in this directory, with one named
`Print Assumptions` per line. In Bash, for `Candidate.v`, run

```bash
mapfile -t prior < <(python3 -c 'import json
print(*json.load(open("../evidence/lean4lean-rank-v1/result.json"))["modules"],sep="\n")')
python3 -B indexed/check.py build "$WORK/arity" "$WORK/candidate" \
  "${prior[@]}" ZeroFuel Candidate --lean-root "$LEAN_ROOT"
python3 -B indexed/check.py review "$WORK/candidate" --lean-root "$LEAN_ROOT"
```

Preserve the evidence directory under a new name. Do not replace
historical records or commit the compiled objects.
