# Restore the caller and align the first-phase return

The [proof comparison](comparison.json) replaces the PUSH and RET
steps with the [checked diagnostic](../x64-reply-done-focus-v1/README.md).
The [earlier source](initial/) remains available. The ordinary compiler
checked X64ReplyDone in 11.417 seconds. Seven more modules compiled,
including the branch choice, mapped continuation, actual ownership,
status, reply and alignment to the first-phase execution.

X64DriverNumericAligned timed out during compare_returns. Compilation
continued until X64SeqReturn reached the process group memory limit
while rewriting the layout for a marked reply. The [driver](driver-exit.json)
exited with status 1. The [archive comparison](verify.json) retains
both stops. There are 1,867 verified compiles, one recorded timeout,
one resource stop and twelve unvisited modules. The [origin review](check-origins.log)
matched [a fresh check after reconnecting](reconnected-origins.log).
The build and new-object archives were rechecked. No kernel result
or complete report for this selection.

`proof_acceptance=false`, `full_port_complete=false`.
