# Combined startup and worker selection

This supersedes the [startup selection](../agua-startup-install-v1/README.md)
for the first compiler run. The nine targets include the prior six, plus
the worker observations, arithmetic effects and pin-graph preparation.
The [delta](delta.json) uses `agua-elf-request-rows-v1/plan.json` as its base.
A read-only [forecast](forecast.json) across four origins found 3,581
eligible receipts and 125 new modules in a closure of 3,706 with 45,127
direct imports. A single run avoids loading shared dependency histories
separately. The compiler rechecks eligibility and all inputs.

The [arithmetic draft](../../../../rocq/AguaLPendingPoolArithmetic.v)
uses the generated source bodies of twelve arithmetic functions to protect
the low pool when scratch storage is active. The [worker draft](../../../../rocq/AguaLPendingWorkerReturn.v)
still requires initial bounds and the level graph after a worker call.
The [pin draft](../../../../rocq/AguaLPendingGraphPins.v) restricts the
remaining case split to reachable persistent pushes. It does not prove
their effects. These targets use the original ordered sources and must be
compiled before the [first](../agua-open-workers-draft-v1/README.md) and
[second](../agua-open-install-draft-v1/README.md) open-worker patches.

This is a diagnostic selection. No new kernel result or correspondence
is claimed. The full port remains incomplete.
