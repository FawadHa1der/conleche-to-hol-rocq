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
