# Preserve and execute the caller's two register moves

The [selection](plan.json) extends [the 423-module call build](../x64-main-call-v2/README.md)
with X64MainMoves and AguaLELFCallerImage. It uses the two MOV
instructions compared in [the static inspection](../x64-main-call-v1/README.md).
The six bytes following the CALL are outside the checker text.
The [integrated plan](../agua-pending-verdict-v5/README.md) must also
show that the checker preserves them. This plan alone does not give
execution evidence through the checker or the rest of main.
`full_port_complete=false`.
