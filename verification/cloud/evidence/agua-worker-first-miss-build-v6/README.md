# Full worker build after the dispatch repair

The [two planners](comparison.json) agreed after the change to
AguaLPendingRuleRomCi. The [compiler records](check-origins.log)
verify 6,789 successes, including the fresh dispatch proof and
6,788 reused results. The [partial check](partial.json) covers
2,227 distinct names in 28 closed reports. The [archive](verify.json)
retains the failed row proof and identifies the blocked resolution.

In `piece`, the final conjunct was still unspecified when the arithmetic
tactic ran. The [row trials](../agua-rule-rom-row-focus-v1/README.md)
use the established span equality and growth bound directly.
No recursive result or proof acceptance follows from this build.
