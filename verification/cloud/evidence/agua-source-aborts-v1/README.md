# Abort codes without the x64 dependencies

[AguaLAbortClass](../../../../rocq/AguaLAbortClass.v) uses the exact
64-bit AND and right-shift operations on the L error code. The proposed
`checker_listed` theorem applies the reason table to every failed
source call, including missing names, bounds errors and exhausted fuel.
[AguaLNoVerdict](../../../../rocq/AguaLNoVerdict.v) covers the smaller
set of 1,520 functions whose errors have class zero.

The previous [table inspection](../agua-elf-abort-classes-v1/README.md)
still applies. The two data inputs and their generated file are unchanged.
The [new plan](plan.json) has 395 modules and 5,155 imports. It replaces
the earlier three-target plan for the initial test. The old dependency on
the machine driver brought in 1,323 modules just for AguaLNoVerdict.
The driver now proves the low-bit calculations identical by reflexivity
in the separate [integrated plan](../agua-pending-verdict-v2/README.md).

The v6 compiler origin has matching source digests and imports for 391
modules. Use the ordinary Agua profile and verify all receipts before
reuse. Four new sources await the compiler. `full_port_complete=false`.
