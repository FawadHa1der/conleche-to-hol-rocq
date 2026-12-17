# First attempt at the mapped reader and worker audit

The [plan](PLAN.md) bound all 195 targets. [Request verification](inspect-start.log)
matched all 15,450 inputs to 7,721 modules and eight controls.
The [stop review](inspect-stop.log) checked the driver, terminal result,
receipt, logged files, stop signal, process identity and all 14,099
samples. The auditor started 658 project libraries before the supervisor
stopped it after 1,845.886 seconds. The last measured headroom was
7,448,592,384 bytes, below the required 7,516,192,768. Peak group RSS
was 11,839,180,800 bytes, below the 14 GiB cap. A separate Git diff
was observed near the stop. The supervisor samples cannot attribute
the memory pressure to individual unrelated processes.

The [progress check](inspect-prefixes.log) matched all three snapshots
against the original streams. The [archive](build.tar.zst.sha256)
compared against the build except for compiler objects, which remain
in the native build. Use this revision of the driver to reproduce
[the stop review](inspect-stop.py) with the pinned Python and `-B`.
There is no terminal context summary or partial proof credit.

`recursive_kernel_checked=false`, `proof_acceptance=false`,
`full_port_complete=false`.
