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
