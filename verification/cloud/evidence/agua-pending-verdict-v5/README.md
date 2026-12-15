# A single execution from main's CALL through the two result moves

The [seven-target plan](plan.json) covers 2,008 modules and 24,089
project imports. It retains the complete [interrupted ELF selection](../agua-loaded-elf-driver-v7/README.md),
the [pending source build](../agua-source-pending-v4/README.md) and
the [caller selection](../x64-main-return-v1/README.md). The new
modules preserve the return instructions as well as the checker
text. No change was made to the 1,333 original source hashes or
import lists. The integrated audit profile checked that digest.

[main_call_status](../../../../rocq/AguaLELFVerdict.v) proposes a
common execution from the CALL, through the checker and return, to
the two register moves. The ELF contains the pin data. The entry
state still assumes the argument registers and caller memory before
the CALL. The source trace on a tagged failure can distinguish phase
A from a failure on a pending group. Its stronger decoded conclusion
requires a queue interpretation. The result in RDI and RSI is the
input of the modeled status calculation. The theorem does not execute
the remaining C code or connect each outcome to ConRon.

Use diagnostic compilation before the full recursive audit.
`full_port_complete=false`.

## Partial compile

The [driver](driver.log) reached module 1,975. The
[origin check](check-origins.log) verified 1,949 reused and 21 new
successful compiles across 23,267 files. AguaLEnvPromoteVg tried to
supply the original load equalities after case analysis had rewritten
the goal. AguaLPendingSome split the comparison before unfolding the
right-hand state. Two dependents were blocked.

AguaLPendingDriver stopped at the 300-second cap after 300.08 seconds
with sampled peak RSS of 1,089,720,320 bytes. Its empty compiler log
does not identify which tactic was running. The final 33 modules were
unattempted. The [build](build.tar.gz) retains the requests, logs and
stop receipt. The [new objects](new-compiler-outputs.tar.gz) have
separate checksums for reuse. This run did not enter the kernel audit.

The [Agua recovery trial](restore-trial.log) checked 45,313 files and
made 9,197 exact copies in temporary staging. It confirmed the 1,970
successful compiles and the 300-second stop at the next unprocessed
coqdep entry. The stopped module and the untouched suffix cannot be
used as compiles. Run `python3 -B verification/cloud/restore_rocq_origins.py agua --continuation`
to repeat. Reuse requires the separate live toolchain and receipt checks.
