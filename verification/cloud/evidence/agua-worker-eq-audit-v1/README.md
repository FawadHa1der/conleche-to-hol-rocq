# One recursive audit for the overlapping worker and x64 selections

The [comparison](comparison.json) reproduces the full plan and every
source pin for 7,634 modules, 109,033 imports and 167 ordered targets.
The [read-only forecast](profile-forecast.json) selected an existing
compiler receipt for every module. Both dependency checks, verification
of all actual origins and the complete kernel invocation remain required.
The [84 tests](tests.log) include changes to every new root.

The [origin specification](origins.json) has SHA-256
`5a663d063717244bf883f5fc8d9b78e874e2297d0b791531dcdefda7089f6bf7`.
The first pin command used the generic python3 executable path and failed
the original launch check. Running the same check with the pinned Python
path from the recorded launches reproduced all five identities.
Use that path with rocq_joint_review.py for the start and finish reviews.

The proposed kernel run covers the earlier 112 targets, 55 additional
targets and 15,276 inputs. Use the registered agua-worker-eq profile.
No kernel result is inferred from this plan. `full_port_complete=false`.
