# Retry the 180-target kernel check with unchanged limits

The [previous attempt](../agua-worker-presize-audit-v2/README.md)
stopped on measured headroom. The [retry plan](comparison.json) and
[origin selection](origin-plans.log) preserve all 180 roots, 7,664
modules and 109,840 imports. The [relocation check](relocation.py)
reproduces the only control digest change by replacing the build
name in five paths in identity.json. The saved delta matches byte
for byte. All [84 offline tests](tests.log) passed.

Use the pinned Python with `-B verification/cloud/rocq_joint_review.py`,
the phase `--origins`, `--start` or `--finish`, the build
`agua-worker-presize-audit-v3` and the [specification](origins.json) SHA-256
`6961cbd4d113d37e0e61f0301e8469b4dd3709d8782418d61e515addcfb82db9`.
Only the final phase checks a completed kernel run.
`proof_acceptance=false`, `full_port_complete=false`.

## Completed recursive check

The [driver](driver-exit.json), [terminal return](terminal-tool-return.json)
and [kernel receipt](kernel-receipt.json) agree on success. The
[closed review](inspect-finish.log) verified the preflight commands,
both dependency reports, all 15,336 inputs and the 180 targets.
Each of the 7,664 project libraries was checked once. The
[summary](kernel-summary.txt) has four empty assumption categories.
The [origin review](check-origins.log) hashed 100,694
files and found all 7,664 compiler results. The [archive](build.tar.gz.sha256)
matched all non-object members of the build. The original command
log, including whitespace, remains in that archive.

The kernel took 6,798.426 seconds. Across 52,850
samples the peak group RSS was 12,567,678,976
bytes and minimum measured headroom was 12,278,591,488
bytes. The [progress check](inspect-prefixes.log) matched all 11
snapshots. Run `progress/check.py` offline or with `--attempt`
and the original directory under `/workspace/.proof-native/agua-worker-presize-audit-v3/evidence/`
named `20261217T165307-39bb515974fa4d448b5e828d9e959b01`.
The [streaming writer](progress/append_snapshot.py) checks the preceding
prefix and stores only new complete lines. The reader independently
checks the full chain against the original streams. Neither tool
certifies any part of an unfinished run.

The [source comparison](subsets.py) reproduces [six earlier
selections](subsets.json) inside this one. Use the verified audit
as the next compiler origin. Preserve the four origins in
[origins.json](origins.json), the [stopped request](../agua-worker-presize-audit-v2/README.md)
and the [compiler coverage](../agua-worker-presize-build-v2/coverage.json).

For matching pins, the conditional mapped x64 proof locates
rom_names_to after 375,428–375,524 steps on the same choice stream
unless the ABI target intervenes. The worker derives the sources needed for
nonempty rule tables at a reached successful push. Initial tables, publication
elsewhere, preservation through handoff, further execution and
the end-to-end correspondences are still open.

`recursive_kernel_checked=true`, `proof_acceptance=false`,
`full_port_complete=false`.
