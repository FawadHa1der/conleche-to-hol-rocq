# Worker entry and inductive widths

The [draft](delta.json) uses the [request base](../agua-elf-request-rows-v1/plan.json).
AguaLELFWorkerStamps selects 5,908 modules and 75,358 imports. It extends the
[worker widths](../agua-worker-widths-v1/README.md) without requiring
the cache to be cold as a premise of the final theorem.

1. The installation ends with scratch_drop on each branch. Each prior
   completed worker ends with the same helper. Stamp bounds propagate
   across calls, so an actual visit after reset sees stale stamps.
2. The source block check compares the constructor lists, which allows
   comparison of their lengths. The matched basis case uses raw ROM counts.
   On a pin miss, the outstanding width condition concerns the return of
   check_block after successful parameter and shape checks.
3. Dynamic comparison sites are limited to four callers. The worker proof
   restricts the infer, whnf, guard and defeq simulations to states with
   an execution history. It permits a further invariant at each visit.

The [stamp scan](inspect_stamps.log) covers the 1,819 functions, including
the masked writes to the control array. The [initialization check](inspect_initial.log)
covers both installation branches. The [inductive check](inspect_inductive.log)
compares the pin helper to its generated body. From this directory run
`python3 -B inspect_stamps.py`, `python3 -B inspect_initial.py` and
`python3 -B inspect_inductive.py` with the generated sources available.

Compilation and kernel checks are pending. The proof still requires
successful source installation, the block return condition, heap extension
and appropriate worker simulations. `full_port_complete=false`.
