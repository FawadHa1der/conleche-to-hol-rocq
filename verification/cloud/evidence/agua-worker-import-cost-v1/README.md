# Measure Rocq import costs in the worker draft

Run `python3 -B analyze.py` and `python3 -B test_analysis.py -v` here with the
[original worker build](../agua-worker-rules-audit-v1/README.md) available.
The script verifies the pinned dependency plan against Rocq's imports,
checks the first 6,189 driver rows, and reads the compiler's timed Require
commands for successfully compiled temporary-list modules in rows 6064–6189.
The [six tests](tests.log) include an independent reachability walk.

| Local modules including self | Samples | Median import | Median peak group RSS |
| --- | ---: | ---: | ---: |
| At least 6,000 | 12 | 16.33 s | 3,288.5 MiB |
| 3,300–3,600 | 39 | 1.36 s | 880 MiB |

[The analysis](analysis.json) identifies three still-blocked modules.
Remove unused imports in PiMove and ScratchIwList. In AfterPiCopy,
use the existing pool_read_low fact in place of the duplicate low_read
with the same proposition. This removes four dependency edges, keeping
all 6,345 modules, all 24 targets and the entire 618-query report closure.
The median difference suggests a saving of about 45 s for one fresh build
of those three files. They have no baseline compiler time of their own.

A retry must verify the new source plan, both coqdep passes and actual
compiler results. This analysis alone gives no proof credit.
`full_port_complete=false`.
