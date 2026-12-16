# Compilation through the print_verdict acceptance branch

All seven [targets](plan.json) compiled. The [review](diagnostics.json)
records 2,009 reused modules and four new successful compiles. A separate
[origin check](check-origins.log) verified all 2,013 records by hashing
24,094 files. The [build](build.tar.gz) and [new compiler outputs](new-compiler-outputs.tar.gz)
are archived with separate SHA-256 files. See [launch](launch-tool-return.json),
[terminal result](terminal-tool-return.json) and [transcript](driver.log).

| New module | Seconds | Check |
| --- | ---: | --- |
| AguaLELFTailImage | 2.05 | Unqualified orb |
| X64PrintGuard | 45.14 | Explicit projections and local opacity. The first BytesAt change took 36.828 s and Qed took 6.47 s. |
| AguaLELFGuardImage | 1.03 | Loaded guard bytes |
| AguaLELFVerdict | 45.78 | One combined assumptions query for five roots took 43.236 s. |

All four new assumption reports were closed. The [tail](main_tail.json)
and [guard](print_guard.json) inspections matched the 47 instruction
bytes. The two [tail test](main_tail-tests.log) and [guard test](print_guard-tests.log)
suites passed all six tests, including mutations of every byte and
11 source mutations.

[main_guard_status](../../../../rocq/AguaLELFVerdict.v) starts at the
CALL with a constructed pre-call state. It follows the checker return,
ten caller instructions and five instructions ending at JE. The
acceptance PC is 4194304 + 1499863 exactly if the checker's RDX differs
from W 1 and CompletedPending holds for the input and pins. Otherwise
the PC is 4194304 + 1499827. This proof transports the two result words
and preserves the required 778-byte window. The two unspecified flag
bits are consumed by the guard.

The image uses checkerText and guardBytes with a 731-byte gap and
1,441,908 pin bytes. The statement requires a 48-byte saved frame
and an input length bound. Relating the pre-call state to startup,
binding the complete file, executing output and exit, and establishing
the full upstream correspondence remain open. The [recursive run](../agua-pending-verdict-v10/README.md)
is separate. No recursive credit here. `full_port_complete=false`.

## Linux recovery

From verification/cloud, `python3 -B restore_rocq_origins.py agua --continuation`
[reconstructed](restore-trial.log) the complete compiler lineage in a
temporary directory. The trial located inputs for all 2,013 successful
compiles, checked 61,463 files and made 17,162 byte-identical data
copies. No existing origin was replaced. The [recovery procedure](../origin-continuation-v1/README.md)
also describes publication on a fresh machine and separate origin checks.

The helper pins the three operator stop records and checks the request,
process identity, signal, command log and interrupted position. These
attempts give no reusable object for the stopped module. All 71 tests in
`python3 -B -m unittest test_rocq_incremental test_rocq_fresh_v2 test_restore_rocq_origins`
passed. Recovery provides no independent kernel result.
