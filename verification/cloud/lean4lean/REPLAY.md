# Replay of the dependent-observer extensions

The [bounded separation](bounded/README.md), [preservation test](comparison/README.md),
[halting reduction](safety/README.md), [finite classification](safety/SMALL.md)
and [executable admission result](admission/README.md) share a versioned
chain of checks. Run these commands from `verification/cloud/lean4lean`.

After the admission stage below, follow [the selector and admission
extension](next/REPLAY.md) for the complete graph, symbolic level,
promotion and singleton proofs. The numerical totals below refer
to the earlier admission checkpoint.

## Inputs

Use this branch and a separate checkout of
[LeanPort at 5aaf5789](https://github.com/FawadHa1der/lean4lean-to-rocq-hol/tree/5aaf5789ca978a823f2bca76d8882281b61cdf79).
Set `LEAN_ROOT` to that checkout's absolute path, for example
`export LEAN_ROOT=/workspace/leanport`. The historical source pins are
retained. No writes to that checkout are needed.

The new checks use Rocq 9.3.1 with Stdlib 9.2.0 and OCaml 5.5.2. The
earlier dependent-observer audits used Rocq 9.2.0. The standalone
[arrow calculus](arrows/EXACT.md) also has a Coq 8.20.1 replay.
Keep those environments separate. The incremental drivers verify
object hashes as well as source hashes. A different build of the prover
may produce different objects even with the same displayed version.

### Reconstruct the research toolchain on Debian amd64

The [package manifest](bounded/packages.sha256) gives the exact six
inputs used in this run. Obtain the specified Debian packages from a
trusted archive. Their original pool directories under
`https://deb.debian.org/debian/pool/main/` are as follows.

| Package | Pool directory |
|---|---|
| coq, libcoq-core, libcoq-core-ocaml | c/coq/ |
| libc6 | g/glibc/ |
| libcoq-micromega-plugin | r/rocq-micromega-plugin/ |
| libcoq-stdlib | r/rocq-stdlib/ |

If an old version has left the mirror, use the Debian snapshot archive.
The helper checks the package hashes, unpacks in a fresh directory and
runs a small proof and recursive check. It uses the included dynamic
loader only for the prover, its worker and its checker. It needs Bash,
dpkg-deb and coreutils. Run in a fresh shell with no other prover
environment active.

```sh
bash bounded/prepare-rocq.sh /path/to/debs /path/to/new-toolchain
source /path/to/new-toolchain/env
rocq --version
```

## Fresh proof replay

Set `WORK` to a writable scratch directory. The four build destinations
under it must be unused. The first command compiles 119 libraries from
source. Subsequent stages reuse these objects and compile the additions.
Every stage runs the recursive checker on the full accumulated list.
The last two stage drivers also inspect historical evidence in this
repository. Keep the original records in place.

```sh
set -e
python3 -B bounded/replay.py "$LEAN_ROOT" "$WORK/bounded"
python3 -B comparison/replay_preservation.py "$WORK/bounded" "$WORK/preservation"
python3 -B safety/check.py "$WORK/preservation" "$WORK/census" \
  Stuck Observe Guard Halting Compatible Strategy Scott DiagonalSafety Cost CompatibleCost \
  Enumerate Duplicators Small Census FiniteSafety --lean-root "$LEAN_ROOT"
python3 -B admission/check.py build "$WORK/census" "$WORK/admission" \
  Fixture Fuel Gate Project Boundary Generated --lean-root "$LEAN_ROOT"
python3 -B admission/check.py review "$WORK/admission" --lean-root "$LEAN_ROOT"
```

The final checker includes **147 project libraries**, 311 with
dependencies. The 663 named Joint assumption queries are cumulative.
The context summary reports predicative Set, no rewrite rules, no
axioms, no dependence on type-in-type, no unsafe fixpoints and no
assumed positivity. The additional Rocq 9.3.1 category for inductives
relying on indices not mattering lists Corelib.Init.Datatypes.eq_true,
Stdlib.Logic.EqdepFacts.eq_dep and Corelib.Init.Logic.eq. The complete
summary is retained in the [record](../evidence/lean4lean-admission-v1/check.log).

## Second build

The [second archive](../evidence/lean4lean-reproduction-v1/) was produced
from the same source pins with the six packages extracted anew into
a different directory. The second run started with no project objects.
All 147 final project object digests matched. The two builds used
the same prover and machine. This comparison tests reproducibility
across directories and fresh builds. It supplies no independent
implementation of the kernel.

The final record has the census, preservation and bounded records
nested under it. The second bounded compilation logs have the same
digests as the first, so the first archive supplies those bytes.
Elapsed times and path-dependent kernel logs are allowed to differ.
Check both chains, the common digests and the second bounded log with

```sh
python3 -B admission/reproduce.py --lean-root "$LEAN_ROOT"
```

## Offline review and separate experiments

These commands inspect archived evidence and current source digests.
They do not run the prover. The first traverses the main chain including
the comparison, preservation, bounded and census records. The smaller
intermediate runs have their own records. The last command covers four
older audits and uses Git history in both source checkouts.

```sh
python3 -B admission/check.py review ../evidence/lean4lean-admission-v1 --lean-root "$LEAN_ROOT"
python3 -B safety/review.py ../evidence/lean4lean-halting-v1 --lean-root "$LEAN_ROOT"
python3 -B safety/review.py ../evidence/lean4lean-safety-v1 --lean-root "$LEAN_ROOT"
python3 -B dependent/review_all.py --git --lean-root "$LEAN_ROOT"
```

For the two finite experiments use Node 24 separately.

```sh
node arrows/experiment.mjs
node safety/experiment.mjs
```

These results do not complete the general safe-inductive compiler
correspondence or the con-leche and con-agua end-to-end port.
`full_port_complete=false` and `proof_acceptance=false`.
