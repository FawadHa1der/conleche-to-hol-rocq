# Recursive reader return and worker call arguments

Retain all three [previous roots](../agua-ordered-effects-v2/README.md).
The pool proof now factors the arithmetic over arbitrary integers, and
the physical memory proof transports the untouched cells before
specializing to the presized memory. Unfold the GCD call explicitly
and load both earlier installation reports directly. These changes
require a fresh dependency plan.

* `X64DriverRomChild` adds ten numeric steps through the cursor update
  and RET to the parent at `rom_name + 148`. The target uses 98 numeric
  ticks from the lookup miss. [Byte comparison](compare.py) covers
  the additional epilogue and reader transfers. It does not establish
  code placement, service behavior or the rest of the parser.
* `AguaLPendingOrderedChildren` uses a graph observation to handle the
  recursive level reader and the string parameter sort. It leaves the
  other four inference callers and the memo conditions explicit.
* `AguaLPendingMissEffects` follows the projection lookup paths back to
  the worker tables. The table invariant and the expression cases
  remain premises. `AguaLPendingMissOrdered` applies this to both
  worker calls with explicit interner inputs.

These are compiler diagnostics. The last retry and the live-row audit
supply candidates, each subject to the normal reuse checks. The
[comparison](comparison.log) matched the two code fragments, the two
branch destinations and the recursive return address against the
pinned PIE. This comparison gives no execution credit.

The [delta](delta.json) uses the [shared plan](../agua-output-report-v1/delta.json).
Expand as in the [first combined diagnostic](../agua-ordered-effects-v1/README.md).
See the [plan selection](selection.log) and [tests](plan-tests.log).

`full_port_complete=false`.

The driver exited 1 with one timeout, six source errors and 23 blocked
modules. It reused 3,888 successful compiles and added nine. The
7,987-file archive compared exactly. The [origin check](check-origins.log)
verified all 3,897 successful results. No kernel credit.

## Two bounded proof repairs

Rerun `python3 -B verification/cloud/evidence/agua-ordered-effects-v3/compare_timings.py`
from the repository root. It checks both archived retries, the exact
compiler commands and executable, runner, policy, imported objects
and five control files. The two plans, source pins and build identities
differ. The [command times](timings.json) include process startup.

| Module | Earlier stop (s) | Successful compile (s) | Identical .vo inputs |
| --- | ---: | ---: | ---: |
| AguaLPendingHighShort | 300.152 | 4.495 | 30 |
| X64NanonPushReads | 300.066 | 0.659 | 51 |

The stops were timeouts. Neither gives the time the original proof
would have taken to finish. In this run the same 300-second bound
stopped a different frame conversion in `X64NanonPushHead`.
