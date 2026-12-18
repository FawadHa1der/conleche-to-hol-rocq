# Independent Rocq replay of the two ports

The [research note](../../lean4lean/README.md) explains the theorems, scope and counterexamples.
The [source commit](https://github.com/FawadHa1der/conleche-to-hol-rocq/tree/d942b6930f6523a394c721e78935e2eaec4f416d/verification/cloud/lean4lean)
contains 31 joint modules including the earlier universe bridge. See the
[manifest](../../lean4lean/depth-pins.json) for the Git blob IDs, SHA-256 hashes and names of every assumption query.
All ten LeanPort source files matched the recursive Git tree at
[5aaf5789](https://github.com/FawadHa1der/lean4lean-to-rocq-hol/tree/5aaf5789ca978a823f2bca76d8882281b61cdf79/rocq).
All 26 ConLeche files matched [d4cb0b1e](https://github.com/FawadHa1der/conleche-to-hol-rocq/tree/d4cb0b1e6bf5b0cfb03ba81e08d52dfee71e67f4/rocq).
No file in either imported kernel changed.

## What passed on 2026-12-18

* The [driver](../../lean4lean/check_depth.py) used a new directory, 67 copied source files,
  the shared Linux job supervisor and pinned toolchain. It checked the exact object set between
  commands. There were no pre-existing project objects. Dependency sorting, 67 serial
  compiles and a single recursive `coqchk -o` over **every** target passed.
* All 149 named queries in the Joint modules printed `Closed under the global context`.
  The kernel log contains one check of each named constant and each selected library.
  No axioms, type-in-type dependencies, unsafe fixpoint dependencies or assumed positivity
  were reported. The nine warnings in imported files concerned deprecated `From Coq`
  imports and representation of large naturals. The joint modules printed only the expected answers.
* The command interval was about 89 seconds. The largest sampled sum of process RSS was
  about 1,161 MiB. These measurements refer to this isolated build. They say nothing about
  resources needed for the 195-target audit or a native deployment.
* A closed conditional theorem still requires its premises. In particular the model
  results quantify over a ConLeche `SetTheory` instance, with classical laws in that
  interface. The general kernel transfer also takes an environment model.

## Review and replay

The [result](result.json) indexes all 69 receipts and the named constants. The
[complete command archive](commands.tar.gz) contains requests, admissions, command logs,
memory samples, final memory reports and receipts. The [driver log](full-1.log) summarizes
the run. The [offline reviewer](review.py) verifies the [archive hashes](archives.sha256),
command lines, tool identities, object hash chains, source hashes available in this checkout,
serial order, resource policies, 829 memory samples, exact queries and kernel log.
It uses the recorded paths as data. It does not import objects or rerun Rocq.
See the [review output](review.log).

For a fresh replay, use a checkout of the linked LeanPort revision as `LEAN4LEAN_ROOT`
and set `NEW_BUILD` to an absent directory outside both repositories. Run from this
repository with the pinned Linux installation and shared lock. The driver accepts
`--prefix` for the installation. The exact toolchain digest is checked at runtime.

```bash
py=/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12
"$py" -B verification/cloud/evidence/lean4lean-depth-v1/review.py
"$py" -B verification/cloud/lean4lean/check_depth.py "$LEAN4LEAN_ROOT" "$NEW_BUILD"
```

The [diagnostic archive](diagnostics.tar.gz) contains 44 earlier development runs,
their local helpers, joint source drafts and supervised command records.
They reused previously checked or diagnostic objects for fast iteration.
Of 268 diagnostic compiles, 20 failed during proof development. These attempts
are preserved separately. The reviewer verifies the archive digest only for this
historical material. No diagnostic objects entered the fresh replay.
No compiler objects are distributed. The [LeanPort license](../../lean4lean/LeanPort-LICENSE)
and [notice](../../lean4lean/LeanPort-NOTICE) accompany the adapted LevelSat proof.

The 195-target job remains paused. No HOL Light or actual x64 check is counted here.
`proof_acceptance=false` and `full_port_complete=false` refer to the full port.
