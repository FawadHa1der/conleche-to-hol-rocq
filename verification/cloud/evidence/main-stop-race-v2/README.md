# Testing both worker shutdown paths

After releasing inactive file cache on project-owned files, the same
[plan](plan.json) passed admission. The [diagnostic](diagnostics.json)
verified 1,744 reused compiles and added StopRace, StopFirstGet and
StopSingleton. The seven assumption queries in those three modules
reported closed results. StopRaceCatch and StopNextClaim failed.
Five dependents were blocked. The [origin check](check-origins.log)
verified all 1,747 successful compiles and hashed 19,891 files.

The [build archive](build.tar.gz) and [new compiler outputs](new-compiler-outputs.tar.gz)
have SHA-256 sidecars. The [launch](launch-tool-return.json) and
[terminal return](terminal-tool-return.json) preserve the failed run.
The [next plan](../main-stop-race-v3/README.md) changes only the two
failing files. Recursive checking is pending. `full_port_complete=false`.
