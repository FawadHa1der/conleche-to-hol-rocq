# Transport stack reads before specializing the second ROM call

Keep the ABI, fuel and second entry interface. Factor the proof into
symbolic memory and register equalities before substituting the
machine state, including the exhausted case. This avoids asking
conversion to normalize nested eight-byte loads and stores at Qed.
Use natural indices in the local stack lemmas and stop the address
proof once equality is closed. The report and its 55 names are
unchanged.


The [plan](retry-plan.json) rehashes all 1,695 sources and reparses
4 new or changed modules. The driver checks both dependency
reports, pins and matching compiler origins again.

`proof_acceptance=false`, `full_port_complete=false`.

## Compiler diagnostic

The driver exited 1 with 1,679 verified reuses, 5 new successes,
2 direct failures and 9 blocked modules. The [driver check](verify-driver.log)
matched the terminal tool return. The [archive](verify.json) matched
all 3,475 files and the [origin check](check-origins.log) verified
1,684 successful compiles across 22,477 files.

The vector memory and instruction steps, name history, name loop
and source pairing compiled. The vector store stalled while comparing
the word read with the machine memory. The call frame reached Qed in
call_names and stalled there. Both hit the 300 second limit. The
report did not run. Separate the two memory equalities and keep the
instruction state symbolic through record construction.

No new kernel credit is claimed. `full_port_complete=false`.
