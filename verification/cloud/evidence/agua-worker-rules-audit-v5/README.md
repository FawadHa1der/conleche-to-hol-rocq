# Disambiguate promotion of level lists

Use [v4](../agua-worker-rules-audit-v4/README.md) as compiler origin.
The imported slice trace also exports Levels, with a different type.
Qualify the intended promotion constructor in the local row notation,
the dependent slice lemma and its proof. The [comparison](compare.py)
checks five constructor qualifications and one matched unfolding of
the high pool index on both sides of an arithmetic goal. It verifies the same
24 roots, 86,784 imports and 618 queries.

The [plan](retry-plan.json) rehashes all 6,345 sources and reparses
3 new or changed modules. The driver checks both dependency
reports, pins and matching compiler origins again.

`proof_acceptance=false`, `full_port_complete=false`.

## Compiler result

The [driver](verify-driver.log) exited successfully. The [origin
review](check-origins.log) verified all 6,345 compiler results across
79,119 files. There were 6,336 matching reuses and 9 new
compiles. No modules failed or were blocked. The [archive](verify.json)
matched all 12,804 files. The new objects are [saved separately](new-compiler-outputs.tar.gz.sha256).

The [closed context](closed-AguaLWorkerRulesAssumptions.json) is
bound to the successful compiler receipt. The separate
[reconstruction](recheck-merged.json) reproduces the original 529
worker and 89 rule queries from 177 files and checks the corresponding
[log](merged.log). That second check alone does not verify receipts.

AguaLPendingRuleStartResolved.both gives infer and whnf effects
assuming the ordered visit and handoff, graph, table, sort and name
facts, parameter sources and rule histories. Deriving all these facts
from the initial machine and maintaining the histories are still open.

These additions await recursive kernel checking. `full_port_complete=false`.
