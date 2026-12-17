# Guarded reserved calls, writes and return

The [three call sites](bytes.json) start at 2125397, 2125438 and
2125484 before relocation. The [remaining 118 bytes](publish.json)
start at 2125530. The byte comparisons checked 251 bytes in total
against the pinned executable and the linked image. Each guard can
reach ca_error. Each decrement can transfer to ca_exhausted before
a new call.

The [trace draft](../../../../rocq/X64ReservedTrace.v) composes
the guarded calls using each actual remainder of the choice stream.
Normal returns restore the spilled handle and all untouched slots.
[The caller](../../../../rocq/X64DriverReservedCalls.v) carries the
list and zero handles through the remaining calls, including both
unary arguments. The final guard either rejects a wide sort handle
in four steps or the nineteen steps through RET write the three
handles and set slot 0 to one. The [final state](../../../../rocq/X64RomPublishResult.v)
includes the four physical loads and the source heap. The return
address in slot 5 before intern_ls remains an explicit premise of
resume_list, along with the previous trace, memory and fuel facts.

The [two planners](comparison.json) agree on 1,736 modules and
25,515 direct imports. The selection combines the [intern_ls draft](../x64-rom-list-call-v1/README.md)
with the later [tail proof](../x64-rom-pair-report-v7/README.md),
which still times out. The [assumption report](queries.json) covers
152 exported names from 25 additions. These sources are uncompiled.
Retain all earlier targets and replan after corrections.

`proof_acceptance=false`, `full_port_complete=false`.
