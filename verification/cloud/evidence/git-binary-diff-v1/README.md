# Lower Git memory use during archived evidence comparisons

A recurring raw diff was observed near [two reserve stops](../agua-worker-first-miss-audit-v2/README.md).
Reproduced with Git 2.56.1 on 514acbc43444bc68ce65951352aa2d963347b843
against the locked port base, between proof jobs. We compared all three
17,981,363-byte streams with cmp. Their SHA-256 hashes and 67,731 raw
records agree. Git already classified every selected path as binary.

| Run | Git max RSS (KiB) | Cgroup growth to sampled peak (bytes) | Seconds |
| --- | ---: | ---: | ---: |
| [Without attributes](base.json) | 4,734,716 | 7,863,803,904 | 34.908 |
| [Command only](candidate.json) | 345,464 | 6,767,071,232 | 36.687 |
| [Local checkout](local.json) | 344,176 | 6,796,992,512 | 35.280 |

This reduces peak process RSS. File cache still costs several GiB.
Starting conditions varied and a concurrent diff affected the baseline.
The observations do not establish a wall time improvement, a causal
explanation of either stop or a bound on future memory use.

[select.py](select.py) selects 1,015 literal archive, part and binary
paths from that specific baseline only. A trial with extension globs
changed counts on six text files with binary suffixes and was rejected.
The workspace uses the exact approved-by-comparison bytes as its only
.git/info/attributes file, previously absent. Its SHA-256 is
`e6c863e654796458f94d5fe589c5eff8281a5cc7da7b33861b7df68db28ddc02`.
To undo, move that file aside after checking its digest. Undo before
replacing any historical binary with text. No tracked attributes,
excludes, proof inputs, memory limits or global settings changed.

For reproduction copy [check.py](check.py) and [select.py](select.py)
to an empty scratch directory. Use the published historical-checkout-v3
rules, the same clean tracked revision without local attributes, the
pinned Python with -B and the repository root as working directory.
Run check.py base, redirect select.py on base.raw to candidate.attrs,
run check.py candidate and compare both raw files. The local mode is
the same command as base after installing the verified bytes locally.
Each measurement followed release_proof_read_cache.py between jobs.
The historical archives mode of the script is unused in this procedure.

`proof_acceptance=false`, `full_port_complete=false`.
