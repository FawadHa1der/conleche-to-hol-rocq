# Recursive check of linked input, worker and x64 paths

[The launch](launch-tool-return.json) selects 48 targets, 5,535 modules
and 70,743 direct imports. [The plan](delta.json) uses the
[request base](../agua-elf-request-rows-v1/plan.json). The
[receipt forecast](forecast.json) checked 66,196 files, finding 5,511
reuses from the [linked frontend](../agua-elf-linked-queue-v3/README.md)
and 24 additional entries from the [guards and mapping selection](../agua-guards-and-map-v4/README.md).
The [request check](inspect-start.log) matched all 11,077 inputs.
This records a launch. Inspect the terminal result separately.

The dedicated `agua-linked` profile binds the complete target order and
the hash of every source digest and direct import list. It preserves
the 1,333-module checker and 2,062-module return selections. Other
profiles and the pinned Linux runner are unchanged. [136 tests](profile-tests.log)
cover the driver, forecast and evidence tools.

The [preflight](preflight.json) measured 24,747,565,056 bytes of effective
headroom. The objects total 254,932,311 bytes. The earlier return
check peaked at 8.19 GiB for about 168 MB of objects. Proportional
scaling suggested about 12.4 GiB. That estimate is uncertain. The
new checker profile allows 14 GiB and 21,600 seconds, with the same
7 GiB live reserve, 0.1-second monitoring and full assumption checks.
The frozen memory review and earlier historical limits remain unchanged.

This selection connects the prepared entry and print arguments to
source rows and a typed queue. The mapping paths retain foreign service
frames and the worker reduction still has semantic obligations.
Even a successful kernel check would leave `full_port_complete=false`.
