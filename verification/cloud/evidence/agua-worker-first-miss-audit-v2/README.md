# Second memory stop during the joint audit

The [retry plan](PLAN.md) changed how the driver retains parsed records
and clean file pages. The [comparison](relocation.log) checked that the
graph, origins, proof commands and resource limits stayed fixed.
Measured headroom at kernel admission grew from 22,786,736,128 to
27,052,490,752 bytes. Both admission records remain in the build
archives under their respective kernel command directories.

The [stop review](inspect-stop.log) verified 12,130 samples and the
terminal records. After 1,562.936 seconds the supervisor sent SIGTERM
to the checker for a live reserve violation. Headroom had fallen to
7,503,446,016 bytes against the required 7,516,192,768. The peak group
RSS was 11,839,287,296 bytes. A separate Git diff was again observed
near the stop. The [three snapshots](inspect-prefixes.log) matched
the original streams. The [archive](build.tar.zst.sha256) matched
the native directory, excluding its compiler objects.

The kernel had started 647 project libraries. No context summary
was issued. Rerun [the stop review](inspect-stop.py) with the pinned
Python, `-B` and this driver's revision while its inputs are available.

`recursive_kernel_checked=false`, `proof_acceptance=false`,
`full_port_complete=false`.
