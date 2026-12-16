# Recursive audit of ordered workers, linked queue and x64 paths

The [plan delta](delta.json) against the [request plan](../agua-elf-request-rows-v1/plan.json)
combines 57 targets with 6,002 modules and 77,164 imports. The
[launch](launch-tool-return.json) selects the exact `agua-ordered`
profile after [preflight](preflight.json) and [driver tests](tests.log).
The [input review](inspect-start.log) verified 12,011 inputs to the
recursive checker, including the original entries of the 5,535-module
linked audit and the 506-module x64 read audit. Those closures overlap.

The [worker build](../agua-ordered-workers-v3/README.md) supplied 5,982
matching compiles and the [linked queue](../agua-elf-linked-queue-v3/README.md)
supplied the other 20. The command checks all selected targets recursively.
The profile allows six hours and 14 GiB of sampled group RSS, with
7 GiB of required headroom during execution.

This records launch and input checks only. It leaves the source,
reachable-call, resource and operating system premises open.
`full_port_complete=false`.
