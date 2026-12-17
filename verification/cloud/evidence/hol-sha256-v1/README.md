# Keep proof execution serial and hash large inputs concurrently

The [new supervisor](../../linux_job_parallel.py) changes the two
input hash sweeps. Three threads hash files of at least 1 MiB,
largest first. The caller handles smaller files. The original order
of the SHA-256 map is restored and the workers are joined before
any command is launched. Both sweeps read every byte anew. There
is no digest cache between checks. Compiler and proof commands keep
their individual receipts, process checks, deadlines and resource
limits. Linux remains the target platform.

The [source comparison](../../test_linux_job_parallel.py) recovers
the original pinned supervisor exactly after reversing those two
changes and removing the helper. [Further tests](../../test_hol_parallel_hashes.py)
compare execution, reconstruction and resource checks to their
predecessors and exercise a failing run before launch. The [original
tests](tests.log) and [extended driver tests](monitor-retest.log)
passed. Use the [final checksums](retest-checksums.log) after the
additional test coverage. The original executable pins are unchanged
for historical reviews. Only the new supervisor digest is valid for
the [new request](../hol-rows-356-567-v2/README.md).

## Paired input sweeps

The [benchmark](benchmark.jsonl) used three repetitions on anonymous
files with 525,713,408 bytes per sweep. All ordered hash maps agreed.

| File sizes | Files | Median serial | Median concurrent | Ratio |
| --- | ---: | ---: | ---: | ---: |
| Largest 96 MiB | 4,778 | 0.688 s | 0.275 s | 2.50× |
| Largest 290 MiB | 4,776 | 0.702 s | 0.442 s | 1.59× |

These measurements concern synthetic hash sweeps only. The [recipe](preview.json)
is byte-identical to the earlier source preview. The live predecessor
preview adds two controls and retains all 194 commands.

```sh
/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12 -B -u verification/cloud/bench_linux_job_parallel.py --repeat 3
```

`proof_acceptance=false`, `full_port_complete=false`.
