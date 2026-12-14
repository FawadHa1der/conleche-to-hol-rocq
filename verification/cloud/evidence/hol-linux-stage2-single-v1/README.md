# Stage 2 Linux replay, first attempt

The first 38 commands passed (36 compiles, link and linked-unit inspection).
The 39th command exited 2 in Source_refinement_inference with
`Failure("solve_goal: Too deep")`. No stage 2 mathematical unit or export
received credit. The prestate and admission controls loaded before this
failure. The supervisor returned a nonzero driver exit as required.

The preserved runtime log is inside build.tar.gz at
`hol-linux-stage2-single-v1/evidence/20261214T160349-ca8c85c0a0434b0c9255004e9b867c65/command.log`.
After the failure, replay_hol_stage2.prefix_digest matched the accepted
342-source transcript (31,626 rows, SHA-256
`05e0d8148e7d67f6e1696bfe9f98502037efba6cbd00996cdb0961cb4ab4b3d1`).
The BASELINE state before STAGE2_LOADING matched origin({}) exactly,
including 72 types, 2,096 constants and 1,995 term rows. This comparison
does not establish a poststate or permit proceeding to stage 3.
