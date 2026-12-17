# Check the proposed joint selection before kernel registration

The [comparison](comparison.json) uses the worker-call audit, NSTR
entry, equality return and [presize compiler plan](../agua-worker-presize-build-v1/README.md).
The four selections contribute 7,186, 40, 7 and 431 distinct
modules in that order. The total is 7,664 modules, 109,840 imports
and 180 targets. Both the earlier 167-target proposal and the
174-target selection remain intact, including all source digests,
ordered edges and earlier target and dependency orders. The complete
174-target selection is a prefix.

Run [compare.py](compare.py) with the pinned Python and `-B`
from the checkout root. The independent full traversal, replan and
ordered union must give identical plans and source pins. Keep this
projection as a control if compiler repairs require a new one.

This is a proposal. It requires a successful compiler origin,
all 20 closed reports, a separately registered profile, the exact
15,336 kernel inputs, and complete origin and recursive review.
Do not use a failed or changed compiler selection as this proposal's
fourth origin. `proof_acceptance=false`, `full_port_complete=false`.
