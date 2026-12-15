# Match worker handle creation to the retained drain

The [plan](plan.json) preserves all 1,776 modules and dependencies from
[the first draft](../main-stop-drain-v1/README.md). Use this version
for the first compiler run. The Stored proof adds the projection of
the ordered creation events and counter allocation from the same
spawn prefix used to establish the drain. The proof uses named worker
equalities when ruling out incompatible task transitions. The other
sources are unchanged.

Compilation and recursive checking are pending. `full_port_complete=false`.
