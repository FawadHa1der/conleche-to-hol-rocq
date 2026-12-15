# From the checker return through the accept branch

The seven-target [plan](plan.json) contains 2,013 modules and 24,187
project imports. The original 1,333 ELF modules retain the same hashes
and dependencies. The fixes for [v5](../agua-pending-verdict-v5/README.md)
use the rewritten load goal, expose the growth comparison on both sides
and specialize the phase-A lemma with opaque fuel. The driver also
uses U_W for word comparisons and direct projections of equivalences.

[main_guard_status](../../../../rocq/AguaLELFVerdict.v) aims to take
one execution from the CALL in main through the return, stack cleanup
and the conditional jump in print_verdict. It preserves the code and
48 bytes of saved stack data across the checker. The postcondition
relates the branch to the live checker and the two-phase source
predicate. This still assumes the pre-CALL state. The output paths,
exit and complete upstream correspondence remain open.

The [ten return instructions](main_tail.json) and [five guard
instructions](print_guard.json) match the authenticated ELF. The
[tail tests](main_tail-tests.log) and [guard tests](print_guard-tests.log)
reject changes to all 47 instruction bytes and eleven source mutations.
For a local replay, set X64_CHECKER_ELF to the archived Linux checker
and run these commands in `verification/cloud`.

```sh
python3 -B -m unittest -v test_inspect_x64_main_tail test_inspect_x64_print_guard
python3 -B inspect_x64_main_tail.py --elf "$X64_CHECKER_ELF"
python3 -B inspect_x64_print_guard.py --elf "$X64_CHECKER_ELF"
```

These are static comparisons. Compilation and recursive checking remain
pending. `full_port_complete=false`.

## Timed diagnostic

The [origin inspection](check-origins.log) verified 1,970 prior
compiles and two new ones. AguaLPendingSome took 1.85 seconds and
AguaLPendingSomeFrame 3.29 seconds. The earlier load equality issue
in AguaLEnvPromoteVg was resolved. A later field rewrite failed at
line 211. One dependent was blocked.

The last completed command in AguaLPendingDriver was the rewrite
at offsets 3118–3139, immediately before an unqualified
`discriminate`. The [operator stop](timed-stop.json) verified the
single worker's process identity and sent SIGTERM after 62.93
seconds to avoid spending the remaining four minutes on that step.
The runner recorded exit -15 after 63.14 seconds. The stop record
and final receipt agree on the log digest. This was a manual stop,
distinct from the wall limit in v5. The [build](build.tar.gz) and
[new objects](new-compiler-outputs.tar.gz) retain their SHA-256
sidecars. No kernel audit ran.
