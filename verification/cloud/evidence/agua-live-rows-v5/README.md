# Pool loop continuation

Use the 6,833 verified results from the [previous retry](../agua-live-rows-v4/README.md).
The normal branch now applies the induction hypothesis at the whole
while loop, using the intermediate state from the body. Its control
predicate reduces to the same one used for the body.

The [delta](delta.json) is relative to the [shared plan](../agua-output-report-v1/delta.json).
See the [first diagnostic](../agua-live-rows-v1/README.md) for expansion.
`full_port_complete=false`.

## Complete diagnostic

The [driver](driver.log) completed all 6,841 modules with 89,947 imports
from twelve targets. All eight remaining modules compiled and 6,833
were reused. The [post-run origin check](check-origins.log) verified
83,939 files without a missing marker. The [archive comparison](verify.json)
matched all 13,787 retained files. The [new objects](new-compiler-outputs.tar.gz)
were checked against this build. Earlier attempts keep their own status.

The CLI proof joins the modeled sink to the mapped main path and the
source report for one filename. The first failed source pending check
now has an actual worker visit with open scratch. Given the installation
sites, the local simulation at that row cannot hold. Required worker
facts still include live high-tier slice bounds, arithmetic writes, level
children and memo misses. Installation and promotion cases, agreement
of reserved names, full input and service coverage, reverse direction,
parallel behavior and final correspondence remain open.

No recursive credit is taken here. Combine this selection with the
[earlier audit](../agua-boot-audit-v1/README.md) before the next check.
`full_port_complete=false`.
