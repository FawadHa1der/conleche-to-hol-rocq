# Combined loaded-source compile

This is the single run for the [nine earlier targets](../agua-pool-startup-v1/README.md)
and the worker prefix and pin residual targets. It uses the original
ordered sources before applying the [three open-worker patches](../agua-buffered-open-draft-v1/README.md).
There are 3,807 modules and 46,502 direct imports. The read-only
[forecast](forecast.json) found 3,658 eligible compiles and 149 to
compile. The 11 targets share 57 new dependencies. Verify actual reuse
against the driver result. The [delta](delta.json) uses the original
[request plan](../agua-elf-request-rows-v1/plan.json).

`AguaLPendingWorkerLoaded` aims to derive the high pool size from the
loaded ABI and retain the persistent graph through earlier workers using
their actual resets. For queues of length at least two the three low
slice bounds are still premises. `AguaLPendingPinResidual` reduces the
remaining graph effects to name and level pushes and selected slice
bounds. It does not establish their correctness. Compilation is diagnostic,
with no correspondence or kernel acceptance. `full_port_complete=false`.
