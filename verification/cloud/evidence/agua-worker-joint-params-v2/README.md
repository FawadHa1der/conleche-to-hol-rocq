# Track the shared stack and scan two ROM characters

Array 145 also stores expression handles. The proposed stack frame
protects the occupied prefix below control word 137 across successful
calls. It separates the lambda and level writers and requires a
nonwrapping length bound. The [previous check](../agua-worker-joint-params-v1/README.md)
found that the old unrestricted preservation claim failed.

The [source comparison](comparison.log) checked 58 bytes, 13 decoded
instructions, five branch targets and the class entries for E and q.
The draft extends the 150-tick trace by 18 ticks through `rom_name+470`.
It still requires the earlier frame and code placement. Decode and
source matches alone do not establish execution.

The [full plan](selection.log) has 21 targets, 4,012 modules and 51,801
imports. It includes 17 changed modules and 12 additions. Expand the
[delta](delta.json) as in the [first effects diagnostic](../agua-ordered-effects-v1/README.md).
The CLI round trip and [seven tests](plan-tests.log) passed.

## First short trial

The [driver](driver.log) ran for 122.862 seconds and exited 1. Its
[wait status](verify-driver.log) agrees with the terminal tool return.
The [archive](verify.json) compared exactly across 8,166 files. The
[origin review](check-origins.log) checked 50,740 files for 3,948
reused and 12 new successes. The new objects also compared exactly.

The old `pushed_bytes` bottleneck closed in approximately 0.004 seconds.
The next timeout was at the step for offset 163 after the read at 158.
It stopped at 45.103 seconds. There were seven source errors and 44
blocked modules. No proof credit is assigned to these diagnostics.
`full_port_complete=false`.
