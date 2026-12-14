# Stage 2 replay after the inference repair

The revised Source_refinement_inference loaded and verified the four theorems
SOURCE_INFER_BODY_REFINES, SOURCE_INFER_FULL_REFINES, SOURCE_INFER_ONLY_REFINES
and SOURCE_INFER_IO_BODY_REFINES. The next mathematical unit,
Source_cached_control, failed with `solve_goal: Too deep`. All compiles,
link and object inspection passed. The driver exited nonzero and issued no
stage 2 acceptance. All 146 exports remain pending a complete replay and audit.

The runtime evidence is under
`hol-linux-stage2-single-v2/evidence/20261214T162758-5809dcd7136944909c774276507ac81d`
in build.tar.gz. The 342-source prefix was independently compared with
the original using replay_hol_stage2.origin, prefix_digest and state_from_log.
All 31,626 rows matched the original digest
`05e0d8148e7d67f6e1696bfe9f98502037efba6cbd00996cdb0961cb4ab4b3d1`.
The full BASELINE state matched, including all term rows, types and constants.

The next source revision selects the actual polymorphic scrutinee in the
eager-control theorem and splits the result before rewriting pair equalities.
In the cache level proofs it retains the cache-hit equations. All declarations,
theorem statements and export tables are preserved. The original audit
still compares each parsed expected term against the live theorem.
