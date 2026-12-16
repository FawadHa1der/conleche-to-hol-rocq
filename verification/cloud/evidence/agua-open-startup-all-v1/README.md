# Open scratch at an actual worker visit

The [delta](delta.json) against the [request plan](../agua-elf-request-rows-v1/plan.json)
has 68 targets, 6,199 modules and 80,999 direct imports. It covers every
module of the [startup baseline](../agua-loaded-startup-v12/README.md)
and [ordered audit](../agua-ordered-audit-v1/README.md). It changes
53 audited inputs and adds 197 modules outside that audit. This is a
new compiler diagnostic. Recheck the whole closure recursively before
taking any kernel credit.

The [three staged patches](../agua-buffered-open-draft-v1/README.md)
matched all 68 file digests before the following two refinements.
The graph target obtains open scratch at the worker heap and keeps
the closed history at the prepared base. The loaded-source theorem now
uses pin name and level updates and the residual slice-offset cases.
The prepared installation, site updates, ordered calls and necessary
offset bounds remain hypotheses. Neither the earlier contradiction
nor a conditional theorem proves actual worker execution.

The combined selection supersedes the [11-target plan](../agua-open-startup-v1/README.md).
The page-aligned x64 buffered path models the service returns. The
serial setup, checker, and output steps still require their explicit
premises. No Linux service implementation, final write, process exit
or parallel execution is claimed.

**All 6,199 compiles passed.** The [archive comparison](verify.json)
matched 14,376 files and 247 commands. The
[compiler origin check](check-origins.log) verified all 5,957 reuses
and 242 new compiles, hashing 74,294 files. No failure, blocked
module, timeout or missing marker remained. The
[compiler outputs](new-compiler-outputs.tar.gz) contain only the new
objects. The [retry archive](build.retry.xz) preserves the sources,
marker lineage, controls and receipts relative to the
[fixed base](../agua-pending-erec-suffix-v4/build.tar.gz).

The [combined diagnostic](../agua-open-combined-v1/README.md) keeps
this selection intact and adds five inputs. The new assumptions
at the proof boundary include the actual installation updates,
slice bounds and worker correspondence. No recursive audit credit
is taken here. `full_port_complete=false`.

The [timing review](timings.json) attributes 1,855.759 of 2,289.351
compiler seconds to 249 assumption reports. Run
`python3 -B verification/cloud/evidence/agua-open-startup-all-v1/measure.py`
to rederive the timings and verify the [grouping proposal](grouped-reports.patch)
from the archived command logs. In five files, 15 trailing reports can
be grouped into five commands preserving every qualified name in order.
`git apply --check` passed. The patch is unapplied to preserve this
compiler origin and its dependents. No speedup is credited for the proposal.
