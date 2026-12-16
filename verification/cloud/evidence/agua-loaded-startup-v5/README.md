# Fifth startup selection

The [plan](delta.json) retains the 3,826 modules from the fourth
selection and changes six source files. The changes specialize the
allocator bound, identify matching branch executions in a filter,
supply the correct caller locals at scratch drop, repair the pin pool
and effects lemmas, and separate arithmetic on old and new slices.
The runner checks reusable original compiler inputs and outputs at
selection. Only diagnostic compilation is requested. The delta base
remains the [request plan](../agua-elf-request-rows-v1/plan.json).

The [receipt review](verify.json) confirmed 2,817 reused compiles and
a resource stop at 300 seconds while closing the forwarding lemma in
`AguaLPendingIwPass`. There were no new successful compiles. The
[sixth selection](../agua-loaded-startup-v6/README.md) moves that
calculation to a width-parametric proof.
