# Workflow review — 2026-12-14

The V13/V14 historical-object recovery route is paused. The independent
fresh build of the pinned 694-module closure passed using `rocq_fresh_v2.py`
and the bounded serial `linux_job.py` runner.
The full project goal is unchanged and `full_port_complete=false`.

## Process changes

The recovery route accumulated review of generated wrappers, review issuance,
and review of issuance, while treating the entire historical evidence closure
as mandatory live input. This added substantial work without advancing a proof
endpoint. One recent selection branch produced 63 source/control evidence files
(445,354 bytes) to derive three operational source files (33,494 bytes).
Those checks are preserved, but they are not proof-completion credit.

For new work:

- Review substantive proof and runner changes once, independently. Routine path
  selection, metadata updates and Git operations do not need a new hierarchy of
  generators, held reviews, canonical issuers and post-issuance reviewers.
- Preserve old evidence in Git and its existing archives. It need not all be
  live input to an independent fresh proof build.
- Use direct, readable scripts and existing runners. Introduce a new abstraction
  only when it solves a concrete recurring problem.
- Allocate agents to actual proof gaps and focused independent review, rather
  than expanding the wrapper chain. Root coordinates Git and serial proof jobs.
- Report compiler execution, recursive kernel acceptance, correspondence, and
  whole-project completion separately. File and assertion counts are not progress
  percentages.

The old route's 15,721-input monotonic capture, historical archive provider,
H/K/R accounting and capture-specific caps remain requirements **if that route
is resumed**. They are not prerequisites for an independent source-only build.
No failed capture is reclassified as successful, and no consumed gate is reused.
All sealed historical source and failure packets remain unchanged.

## Requirements retained

Keep exact upstream definitions and theorem statements, explicit premises,
pinned sources and toolchain, authoritative dependency analysis, bounded serial
execution, actual logs and command receipts, failed-output preservation, and
complete recursive kernel/assumption audits. Never substitute a modeled or
conditional endpoint for the requested actual execution correspondence.

The fresh build must start in a new directory and compile every project module.
It imports no historical project `.vo` files. Its compile limits retain the
already-reviewed exact-source policy from `rocq_extend_partial_v3.py`: the
512 MiB CoreGrowth exception, six 1 GiB pending-source exceptions, the existing
384 MiB/45-second push/writer bounds otherwise, and 4 GiB/300 seconds for other
modules. Recursive kernel checking uses 4 GiB/3,600 seconds and a 7 GiB reserve.
Resource admission and process monitoring remain active. A limit failure must
be inspected and preserved; this decision does not raise any bound.

Read-only feasibility checks found all 694 sources matching the V8 source pins:
3,010,307 bytes, 6,675 import edges, eight targets covering the complete closure.
The three external generated sources and installed toolchain paths are present.
These observations do not claim compilation or kernel success.

## What the new route changed

The old 692/694 promotion attempt remains a failed historical run. The
independent build compiled all 694 and passed the recursive check. Subsequent
runs verify the original compiler receipt, source, toolchain and dependency
objects before reusing any module in a fresh directory. The 242-module
x64 run compiled only three new modules and checked all 242 recursively.

The 239-module store check took 145.53 seconds in the kernel. After linking
the driver through entry, the 242-module check took another 137.26 seconds.
Both results are preserved. For connected changes that are still under
development, use short bounded compiler diagnostics or the incremental
driver's compile-only mode. Group their endpoints for one complete recursive
check before claiming any new checked result. A diagnostic timeout is a
failed experiment and gives no proof credit. Keep failed sources and logs.

The [399-module dispatch run](evidence/x64-prologue-v4/README.md) applied
this approach. The first two builds isolated failures at modules 338 and
392. Local trials exposed an opaque definition, a byte-index conversion,
scope ambiguity and an expensive CALL postcondition conversion. The final
build authenticated 391 earlier compiles, compiled eight modules and spent
157.57 seconds on a single complete recursive check. No intermediate kernel
check was needed for the entry prologue or the CALL proofs in isolation.

For the Main worker build a separate issue was measured headroom. Inactive
file cache counts toward the cgroup's memory.current. Read-only cache advice
on task-owned inactive files allowed the next live measurement to reflect
reclaimed memory. Never count estimated reclamation, exceed a resource
policy or discard compiler evidence to gain admission.

The HOL replay reproduces the mathematical baseline before the new modules.
The first two runs spent most of their time in that prefix. Review the next
dependent proof scripts together where there is a specific shared issue.
Compilation alone cannot expose failures in a dynamically loaded proof.

## Follow-up review after the presize proof

The workflow still spent substantial time repeating development failures
inside large proof runs. Two changes have helped.

- Single-file compiler trials now cover connected Rocq changes before
  another build. The [promotion diagnostics](evidence/agua-checker-reset-guards-v11/README.md)
  preserved 14 compilation failures and a timeout, and ultimately compiled
  twelve files through the actual pair. One new 1,019-module build then
  reached the kernel. The short timeout is a development choice. A slow
  tactic merits inspection before another full run. A timed-out trial
  cannot invalidate a later, separately authenticated success.
- Isolated HOL tests use the archived statements and real prerequisite
  definitions to expose tactic failures before repeating the full prefix.
  The [constant cache](evidence/hol-cached-reads-trials-v1/README.md) and
  [bulk traversal](evidence/hol-cached-bulk-trials-v1/README.md) tests now
  pass all fourteen selected proofs. They still require the combined replay,
  including its full registry comparison.

The [597-module result](evidence/x64-intern-entry-v1/README.md) took one
262.71-second kernel audit after grouping the three conditional presize
updates, return and caller. Source authoring, artifact inspection, and
independent review can proceed while the serial runner is occupied.
Another independent replay of the same inputs solely to confirm a status
update would add time without increasing coverage.

## Full checker and instruction coverage

The [reader audit](evidence/x64-anonymous-v1/README.md) checked all 612
modules and reaches the first anonymous interner after at most 375,574
scalar steps on the matching path. The [source trials](evidence/agua-loaded-anonymous-v1/README.md)
continue through the persistent miss and four checked writes. The new
source files still need recursive checking.

A further development cost would be writing a separate entry-to-callee
proof for every one of the 1,819 functions. The existing generated
checker_driver_execution theorem already handles the entire static
program under a Host. To reuse it for the loaded program, the missing
links are a byte layout and decoder, a proof that fetching from the current
physical memory preserves that execution, and a full check against the
actual artifact. Shorter traces remain useful for exercising those links
or deriving concrete behavior. Repeating the entire entry argument for
each one does not increase general coverage.

The [layout comparison](evidence/x64-whole-layout-v1/README.md) aligned
226,191 directives with 1,132,694 bytes. Each of the 453 parsed chunks
can use the corresponding slice of the width and text tables. The
[compatibility check](evidence/loaded-driver-planning-v1/origin-check.json)
found matching compiler receipts and files for the earlier 54-module
assembly closure and both later dependency closures. Each individual
reuse must still match the current source and dependency objects. A
decoder test in isolation cannot establish instruction subset fidelity,
the load address and separation assumptions, or the runtime bridge to
the upstream checker result.

## Worker trials and integrated audits

A failed attempt at worker initialization took 84.78 seconds in a single
compiler process after 1,726 earlier objects were reused. A [bounded
Rocq session](evidence/main-stop-cleanup-v7/README.md) tested multiple
edits against one set of loaded imports. It exposed a second projection
error before another full run. Its memory rose to the 12 GiB sampling
limit. Use a shared session only for small related groups during diagnosis.
For independent builds retain the ordinary compiler and recursive checker.

The integrated [ELF plan](evidence/agua-loaded-elf-driver-v2/README.md)
combines all 453 code blocks and the 1,819-function driver. Checking the
local blocks alone took more than 42 minutes. Applying the same one-hour
timeout to the much larger combined kernel check risks losing the whole
run. The [integrated profile](AGUA_ELF_AUDIT.md) changes the ceiling for
that kernel command. Its serial lock, reserve, pin checks, input checks
and assumption requirements are unchanged.

## Review of recurring costs — 2026-12-15

The three most useful changes address work repeated after each local
failure or machine replacement.

* Reconstruct Linux compiles from saved receipts. The [temporary
  reconstruction](evidence/origin-continuation-v1/README.md) located
  all 1,744 modules of the first reachable worker path and the first
  1,200 integrated ELF results. A new build checks the live toolchain,
  sources and direct dependency objects again. This also lets us save
  closed batches during long builds without copying a running command.
* Test exact HOL propositions with their dependencies before a combined
  replay. Replacing general search with explicit witnesses reduced the
  same [108-statement run](evidence/hol-chained-application-trials-v1/README.md)
  from 85.90 to 21.78 seconds. Acceptance still requires integrated
  replay and review of definitions, exports and registration.
* Group adjacent changes before recursive checking. For example, the
  [worker audit](evidence/main-stop-acquired-v4/README.md) took about
  588 seconds for 1,743 modules. Keep that cost for a connected result.
  While a proof runs under the shared serial lock, prepare the next
  independent proofs and inspect saved results.

No extra review layers are needed for an ordinary checkpoint. The serial
proof limit, fixed inputs, complete failure records, and final recursive
audits remain part of the project's verification requirements.

### Compiler time and assumption reports

The [114 batch logs](evidence/agua-loaded-elf-driver-v4/batch-timing.log)
have 3,638 reports of closure under the global context. The commands
took 2,666.84 seconds. Rocq's auxiliary files attribute 717.49 seconds
to building proofs and 338.23 to checking them, out of 2,647.80 seconds
of compiler time. The remaining 1,592.09 seconds includes imports,
conversion, assumption reporting and writing outputs. The measurements
cannot isolate the cost of printing.

For new work, put focused assumption queries on the claims being
reported. The [promotion plan](evidence/agua-pending-promoted-v1/README.md)
retains a query on the joined theorem. Keep existing evidence and
source pins intact. For proof credit the independent recursive audit
must still cover every target, all dependencies and all four assumption
categories.

## Measured costs in the combined verdict build

The [timed compiles](evidence/agua-pending-verdict-v9/README.md)
separate tactic cost from assumption reporting. The final query took
43.236 of the 45.78 seconds for AguaLELFVerdict. In each of seven
new files we grouped the names into one query and [checked all 18
roots](evidence/agua-pending-verdict-v8/check_groups.log). If the
combined report contains an assumption, split it by root to investigate.
Keep all targets in the recursive check.

Recover the completed compiles after a replacement machine using the
[continuation trial](evidence/agua-pending-verdict-v9/restore-trial.log).
A single seven-target recursive command includes the full hash-checked
1,333-module ELF selection. It also checks the pending source proofs
and the caller through the acceptance test. Replaying the interrupted
ELF selection separately would repeat its most expensive work. The new
command retains the constant trace to distinguish active checking from
an unresponsive job. A progress trace cannot certify a partial audit.

## Reusing plans and HOL preparation

For a new draft, [rocq_plan_delta.py](rocq_plan_delta.py) records the
changed source records, ordered roots and SHA-256 of the full base,
result and pins. Use a full plan for the base so recovery from Git is
a single step. The command reconstructs the recursive order and checks
both byte strings before it creates the output directory. A mismatched
base, missing record or changed pin fails. Never replace an existing
launch. The compiler runner takes the full inputs and verifies the
sources and both coqdep reports exactly as before. The build archive
retains both full input files.

Three initial round trips reproduced 6,387,491 bytes of provisional
plans and pins from 7,985 bytes of changes plus their existing bases.
These are uncompressed sizes. This saves repeated review of thousands
of identical records. It does not shorten kernel checking.

For the [next HOL range](hol_knot_extension.py), the reviewed prefix
can supply 49 pairs of compiler outputs. Verify all 49 before reuse,
execute the initializers in order and compare the earlier audit stream.
That removes 49 compile commands while preserving the kernel run. The
[first extension](evidence/hol-linux-knot-65-110-v9/README.md)
passed replay and independent registration review through row 110.

### Measured costs of suffix retries

The five [suffix retries](evidence/agua-pending-erec-suffix-v9/README.md)
shared source bytes and much of their receipt metadata. One existing
base and five [independent archives](evidence/rocq-retry-archive-v1/README.md)
preserve every non-object file. All five filesystem restorations
matched the prior archives. This saved 39,448,451 bytes across five
retries. The separate object archives and origin rechecks still apply.

In proof development, the timed logs also pinpointed avoidable
conversions. Projecting the saved R15 value before comparing complete
states turned a timeout into a one-second compile. Generalizing the
frame calculation over the image and addresses resolved the 4 GiB
stop. Directly applying the retained-byte equation at each address cut
the argument module from 60.941 to 11.349 seconds. All three changes
kept the resource limits and the kernel-audit requirements intact.

### Combined queue checks and HOL diagnosis

The source-row and block-copy diagnostics shared 2,007 exact module
records. All 2,851 distinct receipts were usable. Selecting the
source-row origin first avoids reading 202 duplicate object paths
(20.7 MB) when revalidating the two histories. The existing hash
cache already handles repeated references to each path.

Keep the declaration ordering derivation at the frontend call site.
The queue theorem takes OrderedChecks and derives preservation of
earlier entries through the successful inductive check. The frontend
composition must still prove OrderedChecks from that handoff.
This let us test the queue and the x64 branches before introducing
2,488 frontend and output dependencies. The main worker build
also supplied all 163 source prerequisites for the rich queue.
Use one combined recursive audit after the linked targets compile.

The row 114 HOL trial loads just the prerequisites needed for the
selected statements. Tracing the proof showed that broad simplification
could erase the hypotheses later searches needed. Explicit option cases,
witnesses and specialization passed the first nine proofs. Each
diagnostic still needs a complete replay and registration review.

### Measured cost of the linked frontend build

Keep the live [150-entry checkpoints](evidence/agua-elf-linked-queue-v2/README.md).
The first 1,028 new compiles used about 2,366 seconds in supervised
commands and 23 seconds between commands. The original command
receipts remain required. Removing a second hash check would save
little time and lose an opportunity to catch a changed file.

For routine retry comparisons, run `rocq_diagnostic_archive.py` with
`verify` and `--compare` to check decoded data against the live build.
Keep full restoration tests for recovery changes. The first 17 temporary
test extractions occupied about 1.4 GiB. Their file contents and modes
matched the retained builds before the temporary copies were removed.
Use the prefix check for each new batch. The [full recovery trial](evidence/agua-elf-linked-queue-v2/trial-shared.log)
also rehearses the historical dependency chains and temporarily used
about 8 GiB of disk and 9 GiB of cgroup headroom. Reserve that trial
for validating recovery changes or rebuilding on a new machine.
Check the actual available headroom again before admitting a kernel job.
Never count potentially reclaimable cache as available.

The [compiler timings](evidence/agua-elf-linked-queue-v2/report-timing.json)
recorded 3,609.208 of 6,337.664 seconds in 2,697 Print Assumptions
commands. The 359 files with repeated reports accounted for 1,280.041
of those seconds. Group the names within each new file where possible.
The [guard batch](evidence/agua-guards-and-map-v3/README.md) preserved
41 names in 13 files and checked that proof bodies were identical.
Leave accepted files intact to keep their dependent receipts reusable.

The [combined audit](evidence/agua-linked-audit-v1/README.md) shares
3,176 modules between the two selections. It reused all 5,535 compiler
results. This avoids duplicate compilation and a second traversal of the
shared prerequisites.

Prefer a single recursive audit of the compiled union when its exact
profile, memory and time budget permit it. The last [2,062-module audit](evidence/agua-elf-return-trace-v2/README.md)
spent over 6,650 seconds in the recursive checker. Checking separately
would traverse the same expensive prerequisites more than once.
Any interrupted run still requires a complete recursive check.

### Changed targets and local conversion cost

For a pinned plan using the same parser, a retry with new ordered
roots can [hash the entire selection and parse only additions and
edits](evidence/rocq-target-replan-v1/README.md). The 7,155-module
case took 0.533 seconds, compared with 9.098 seconds for a full
source parse. Both plan and pin files matched byte for byte.
Keep both coqdep passes and all compiler and kernel checks.

In the [arena proof](evidence/x64-rom-copy-prep-v3/README.md),
abstracting the continuation avoided conversion inside a large bounds
test. The same theorem went from a 45-second timeout to a 2.372-second
compile. For other long sequences the local write or read can often
be checked separately before instantiating its continuation.

### Joint selection and HOL preparation

The [next selection](evidence/agua-worker-copy-selection-v1/README.md)
preserves all 108 earlier targets and adds the memo and call results.
A full parse and a pinned retry reproduced the same 7,182-module
plan and pins in 9.2898 and 0.8463 seconds respectively. The earlier
kernel check took 6,833.514 seconds. Keep both new results in one
recursive request to avoid repeating that common closure.
The [expanded request](evidence/agua-worker-call-audit-v1/README.md)
adds two later results without running the earlier selection separately.

In the [slice integration](evidence/agua-worker-copy-loop-v7/README.md),
replacing five nested module aliases with direct qualified references
reduced the peak from 4,317,106,176 to 3,537,518,592 bytes under the
unchanged 4 GiB cap. Prefer direct references for large imported
modules. Expanding the old aliases reproduced the new source exactly.

The [pin handoff](evidence/hol-pins-handoff-v1/README.md) avoids
preparing the same HOL predecessor twice. The two-directory check
matched all command requests, inputs, files and registry entries.
The live replay still runs every initializer and requires a new
independent component review.

### Measured changes for the return path

Three proof conversions hit the 300-second compiler limit in separate
builds. The proof now establishes a local equality for an arbitrary
list or state first. Only its final application supplies the concrete
ROM or saved machine state. The trials yield no reusable objects.
The complete selection recompiles each change under the standard limit.

| Conversion | Earlier stop | Focused compile | Ordinary compile |
| --- | ---: | ---: | ---: |
| [Entry argument](evidence/x64-rom-check-argument-focus-v1/README.md) | 300.16 s | 3.32 s | [1.53 s](evidence/x64-rom-check-return-v3/README.md) |
| [Vector memory](evidence/x64-rom-check-vector-focus-v1/README.md) | 300.21 s | 3.66 s | [2.06 s](evidence/x64-rom-check-return-v4/README.md) |
| [Five slot updates](evidence/x64-rom-check-outer-argument-focus-v1/README.md) | 300.11 s | 3.35 s | [3.87 s](evidence/x64-rom-check-return-v5/README.md) |

The [frontend report](evidence/x64-rom-check-return-v6/closed-X64FrontAuditAssumptions.json)
checked 448 names from 74 files in 43.953 seconds inside Print
Assumptions. The [separate comparison](evidence/x64-rom-check-return-v6/recheck-merged.json)
matches all eight prior query lists and the final command range.
Short diagnostic timeouts can save time during proof development.
Keep the ordinary limit for the grouped reports because the query
alone approaches the 45-second diagnostic limit. The recursive
kernel audit remains a separate requirement.

### Sharing the HOL predecessor replay

The [joined tail](evidence/hol-rows-1351-1417-v1/README.md) replaces
four full process initializations with one. The [comparison](evidence/hol-rows-1351-1417-v1/comparison.log)
matches each original stage plan, observer and continuation. There
are 24 commands in place of 36, including one runtime in place of
four. All four boundary checks, the predecessor snapshot and all
471 export checks remain required. Failure of any stage gives no
partial credit. Savings in elapsed time remain unmeasured.

## Remaining work

Beyond that batch, substantial proof work remains in both systems: general
inductive/recursor interpretation and installation; complete frontend and
checker semantics; actual worker, waiting, installation, identity and result
behavior; allocating ConAgua guards, installation, folds and fuel; the full
compiler/ABI/ISA/encoded-artifact execution chain; definition-level capstones
and final integrated audits. See [remaining obligations](../STATUS.md#remaining-obligations).

HOL stage 2 passed its 146 export checks and independent registration review.
[Stage 3](evidence/hol-linux-stage3-single-v1/README.md) passed all 129 new
exports and 19 declaration checks. The [remaining inventory](evidence/hol-linux-stage3-single-v1/knot-inventory.json)
recorded 1,353 pending entries at that point. The next 46 rows passed,
leaving 1,307 in the plan. The [row 115 proof changes](evidence/hol-comparison-focus-v1/README.md)
passed six focused proofs in both runs. The [integrated review](evidence/hol-rows-111-166-v8/README.md)
then passed rows 111–166. The [next replay](evidence/hol-rows-167-197-v1/README.md)
passed through row 197, leaving 1,220 sources in this sequence.
The actual x64 unified run covers eight kernels and 22 bounded properties.
The checked matching path reaches ca_f_intern_nanon after both initial
ROM tags. The complete checker machine theorem remains open. These partial and overlapping counts cannot establish an
overall completion percentage or a finish date.
