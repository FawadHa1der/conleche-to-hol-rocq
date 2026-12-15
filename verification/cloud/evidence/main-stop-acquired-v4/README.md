# Worker shutdown after actual commit-loop calls

A recursive Linux Rocq check of all 27 [targets](plan.json) passed over
1,743 modules and 20,167 imports. The kernel ran for 588.37 seconds.
The peak sampled process group RSS was 10,497,318,912 bytes. Minimum
measured headroom was 9,702,719,488 bytes. The [complete output](kernel-summary.txt)
reports no axioms, no dependence on type-in-type or unsafe fixpoints,
and no assumed positivity.

The [first run](../main-stop-acquired-v1/README.md) compiled five new
modules. The next two runs were [refused](../main-stop-acquired-v2/README.md)
at [admission](../main-stop-acquired-v3/README.md). Read-only cache
advice on inactive files, including the large Git transfer, freed enough
space for this run. The 16 GiB ceiling and 7 GiB reserve are unchanged.

The [new proof](../../../../rocq/SourceParallelWorkerStopAcquired.v)
retains acquisitions in the actual commit loop. Given an initialized
history at drain registration, a completed loop and an uncontended
scheduler mutex, it constructs matching worker and mixed-runtime
shutdown executions. The exceptional path selects cleanup. Normal
return additionally requires the quiet diagnostic branch and an
available valid report reference. The separate mutex proof constructs
a schedule for particular releasable readers. Arbitrary contention,
reachability of the premises, fairness, termination and the full
runtime correspondence remain open.

The [build archive](build.tar.gz) retains controls, exact sources,
compiler markers, requests, receipts, measurements, logs and the final
result. All objects are byte-identical to the first run and omitted
here. The original commands used a staged source selection during the
Git transfer. A follow-up comparison found every source identical to
the checkout including the new acquisition proof. All 28 receipt hashes
and their input, output and evidence files were rechecked across the
four runs. The [driver log](driver.log), [launch](launch-tool-return.json)
and [terminal result](terminal-tool-return.json) record this audit.

This result applies to the named closure. `full_port_complete=false`.
