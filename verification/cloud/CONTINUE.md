# Continue the full port in Codex Cloud

**Paused at the user's request on 2026-12-17.** After reading this guide
and [the migration baseline](../CLOUD_HANDOFF.json), use the
[latest continuation instructions](RESUME.md). The 195-target checker
[exited on request](evidence/agua-worker-first-miss-audit-v3/README.md).
The combined 180-target audit remains the last successful one. The
[Lean4Lean universe bridge](evidence/lean4lean-universes-v1/README.md)
passed separately. The full port remains incomplete.

## Current direction — 2026-12-17

**The full port remains incomplete.** The independent Linux rebuild passed
all 694 fresh compiles and recursive Rocq checking of the eight targets and
their complete dependency closure. The [kernel summary](evidence/fresh694-linux-v1/kernel-summary.txt)
has four empty assumption categories. See the [result and scope](evidence/fresh694-linux-v1/README.md).
The earlier 692-module attempt and paused recovery route retain their original
status. No historical project objects entered the fresh build.

Thirty-one further recursive checks passed. The closures overlap.

| Checked result | Modules | Remaining boundary |
| --- | ---: | --- |
| [x64 guard and mode write](evidence/x64-driver-mode-v2/README.md) | 13 | Through the 17th scalar step, before setup |
| [Allocating name slice](evidence/agua-name-slice-v3/README.md) | 202 | Tier-zero words, explicit code bindings |
| [Generated checker bindings](evidence/agua-checker-strings-slices-v1/README.md) | 800 | Typed persistent slice execution and conditional string promotion |
| [Driver to ABI setup](evidence/x64-driver-abi-v1/README.md) | 195 | Conditional continuation from the mode write through a matching Host |
| [Setup guard bytes](evidence/x64-setup-guard-v1/README.md) | 196 | 24 scalar steps to the first descriptor store |
| [Checker descriptor writes](evidence/x64-checker-stores-v2/README.md) | 239 | 5,361 actual store groups matched against generated ABI values |
| [Mode 3 through ca_enter](evidence/x64-checker-entry-v1/README.md) | 242 | 10,928 steps from loaded images to entry, before the checker body |
| [CALL to ca_f_check](evidence/x64-prologue-v4/README.md) | 399 | 10,943 steps, stack and memory representation at the first checker instruction |
| [Mode 3 to ca_f_check_a](evidence/x64-mode-entry-v1/README.md) | 405 | 10,957 steps and matching generated check_a argument, before the callee body |
| [Mode 3 to ca_f_cap_check](evidence/checker-loaded-capacity-v2/README.md) | 538 | 10,966 steps, physical length reads and all 186 source capacity guards |
| [Mode 3 through cap_check](evidence/x64-cap-body-v1/README.md) | 548 | 11,934 steps, zero result, preserved memory and return to check_a |
| [Mode 3 through pin comparison](evidence/x64-pin-loop-v1/README.md) | 561 | 375,322 steps to presize_tables on a match and both pin error paths to ca_error |
| [Mode 3 through presize_tables](evidence/x64-intern-entry-v1/README.md) | 597 | 375,415–375,511 steps to intern_reserved_pins for matching pins |
| [Promotion, reset and slice guards](evidence/agua-checker-reset-guards-v12/README.md) | 1,019 | Successful promotion and reset readiness assumed, actual reset execution derived |
| [Mode 3 through the first two ROM tags](evidence/x64-anonymous-v1/README.md) | 612 | 375,478–375,574 steps to intern_nanon for matching pins |
| [All checker instruction chunks](evidence/x64-checked-layout-v1/README.md) | 281 | All 453 blocks checked at their linked addresses with local target maps |
| [Worker shutdown and cleanup](evidence/main-stop-cleanup-v9/README.md) | 1,738 | No missed sleepers and conditional cleanup for completed shutdown histories |
| [Worker shutdown after acquisition](evidence/main-stop-acquired-v4/README.md) | 1,743 | Completed commit loop, uncontended scheduler, conditional normal and exceptional paths |
| [Source error classes](evidence/agua-source-aborts-v2/README.md) | 395 | Reason table and class zero for errors from the 1,520 no-verdict functions |
| [Loaded x64 acceptance branch](evidence/agua-pending-verdict-v10/README.md) | 2,013 | Prepared caller through checker return and print guard, conditional on live resources |
| [Prepared x64 return](evidence/agua-elf-return-trace-v2/README.md) | 2,062 | Signed job-count load to caller, conditional service or redirected RETs without output |
| [Linked queue, guards and x64 mapping](evidence/agua-linked-audit-v1/README.md) | 5,535 | Typed queue and actual worker calls, open call simulations and service premises |
| [x64 read, resize and region chains](evidence/x64-main-read-local-v4/README.md) | 506 | Conditional service frames and modeled reads, separate entry points |
| [Ordered worker and linked x64 audit](evidence/agua-ordered-audit-v1/README.md) | 6,002 | Original worker state is incompatible with an open scratch visit. Call correspondence and services remain conditional. |
| [Open worker, pins and mapped main](evidence/agua-boot-audit-v1/README.md) | 6,237 | Open scratch at worker entry, mapped fallback and return with modeled services. Worker and installation premises remain. |
| [Mapped CLI, worker rows and installation cases](evidence/agua-rows-audit-v1/README.md) | 6,868 | Phase A cursor updates and the first failed worker visit. Full call and installation simulations remain open. |
| [Ordered worker effects and x64 parent return](evidence/agua-effects-audit-v2/README.md) | 7,032 | 98 numeric ticks from the miss. Worker call, service and installation simulations remain conditional. |
| [Worker parameters and x64 reader](evidence/agua-worker-reader-audit-v1/README.md) | 7,117 | 168 numeric ticks from the miss. Raw temporary reads, ABI and installation premises remain. |
| [Worker slices and internal x64 calls](evidence/agua-worker-call-audit-v1/README.md) | 7,186 | 240 numeric ticks from the miss. Three read sites, entry conditions and all compiler exits remain. |
| [Shutdown contention criterion](evidence/main-stop-contention-kernel-v1/README.md) | 1,747 | Modeled suffix under Valid and SetBegin. Fairness, complete installation and runtime correspondence remain open. |
| [Stored rule publication and mapped presizing](evidence/agua-worker-presize-audit-v3/README.md) | 7,664 | Conditional worker table invariants and the original stream to the first ROM traversal. Other publishers, handoff and remaining execution are open. |

The [open-worker compiler run](evidence/agua-open-startup-all-v1/README.md)
verified 6,199 modules, including 53 revised ordered inputs.
The [joint retry](evidence/agua-open-combined-v2/README.md) compiled all
6,204 modules. It uses the closed graph at setup and open scratch at
a live worker entry. The caller uses the returned empty slot from
`nanon_find` for the anonymous-name insertion. Seven further pin updates,
installation effects, reachable cursor bounds and worker calls remain
open. The buffered control-flow proof reaches the caller's return with
a suitable foreign execution prefix. Redirected returns alone establish
no output. The [71-target recursive request](evidence/agua-open-combined-audit-v1/README.md)
covered all 6,204 modules. The runner [stopped the kernel](evidence/agua-open-combined-audit-v1/inspect-stop-v3.log)
at the live memory reserve after 512.524 seconds and 645 library starts.
The 4,827 samples and two checkpoints were verified. There was no kernel
summary. The next recursive check covered that entire selection.
The [6,210-module retry](evidence/agua-pin-calls-v4/README.md) compiled
the mapped main path through fallback and return, preserving the actual
saved registers. Read [the exact service assumptions](evidence/agua-pin-calls-v2/README.md)
and [the return scope](evidence/agua-pin-calls-v3/README.md). The service
replies are modeled. Pin updates now require the child handles of three
level constructors, and the slice proofs leave twenty cursor writers
and two arithmetic return pairs. Installation effects and worker-call
simulation are still needed. The [joint 75-target audit](evidence/agua-boot-audit-v1/README.md)
includes all 6,204 modules from the stopped request, the concrete
return trace and the corrected pin and boot proofs. It passed in
6,591.084 seconds. Every one of the 6,237 project libraries was visited
once and the [kernel summary](evidence/agua-boot-audit-v1/kernel-summary.txt)
has all four assumption categories empty.

The [live row selection](evidence/agua-live-rows-v1/README.md)
includes the [pool proofs](evidence/agua-worker-pool-v1/README.md),
the [worker insertions](evidence/agua-interner-reports-v1/README.md),
the [grouped queries](evidence/agua-local-reports-v1/README.md),
the [local failure proofs](evidence/agua-local-failure-v1/README.md),
the [CLI cases](evidence/agua-cli-cases-v1/README.md),
the [worker guards](evidence/agua-worker-guard-v1/README.md),
[installation cases](evidence/agua-install-report-v1/README.md),
the [output report](evidence/agua-output-report-v1/README.md)
and the [source report draft](evidence/agua-source-report-v1/README.md).
The joint diagnostic verified 6,791 successes, with eight source errors,
one compiler timeout and 41 blocked modules. Its new sources are outside
the 75-target audit. The [first retry](evidence/agua-live-rows-v2/README.md)
retains all 6,841 modules and uses the successful compile receipts.
The [fifth diagnostic](evidence/agua-live-rows-v5/README.md) passed
all 6,841 with the mapped CLI classification, phase A slice proofs,
name promotion and local failed worker. The three outcomes still
include two possible source failures on machine acceptance.
The [joint recursive request](evidence/agua-rows-audit-v1/README.md)
combined these twelve targets with the previous 75. It passed
in 6,484.031 seconds. All 13,744 input hashes and all ten trace
prefixes matched. All four assumption categories were empty.
The tool session was lost. The surviving driver and kernel were
matched independently and both exited zero. The four failed live-row
retries have a [reversible cache](evidence/agua-rows-copies-v1/README.md).

The [next compiler selection](evidence/agua-worker-nanon-v1/README.md)
has five roots with 38 additional modules. It includes a native
fourteen-instruction path to the first anonymous-name push, arithmetic
and cursor cases, and installation guards. These drafts are outside
the joint recursive request. Use the [extended selection](evidence/agua-live-effects-v1/README.md)
for the next compile. It retains all five roots as dependencies or targets
and adds the remaining arithmetic cases, literal call sites and their
join to both worker calls. The [push return draft](evidence/x64-nanon-return-v1/README.md)
now includes that entire selection and the 68 native steps of the
non-growing push. The [combined return and worker draft](evidence/agua-ordered-effects-v1/README.md)
extends the native path to 88 instructions and derives the input
bounds at both worker roots. The [second attempt](evidence/agua-ordered-effects-v2/README.md)
retains 3,813 successful compiles. The [third attempt](evidence/agua-ordered-effects-v3/README.md)
adds recursive return to the parent name reader, interner child
and memo-table cases. It verifies 3,897 of 3,927 compiler results.
Two arithmetic and memory conversions formerly stopped at 300 seconds
now compile in under five seconds each, with matching object inputs.
The [eighth attempt](evidence/agua-ordered-effects-v8/README.md)
compiled all 3,927, including the 98 numeric instructions through
the parent reader return, the ordered interner child cases and the
two table-backed memo sites. The [joint request](evidence/agua-effects-audit-v1/README.md)
selected 94 targets and 7,032 modules. The first kernel admission
was refused for insufficient headroom. The [retry](evidence/agua-effects-audit-v2/README.md)
passed in 6,620.888 seconds with all 14,072 inputs verified,
11 matching progress snapshots and four empty assumption categories.
The original terminal session was lost. Both the kernel receipt and
the surviving driver's Linux wait status showed a normal zero exit.
The closed
diagnostics have [first](evidence/agua-effects-copies-v1/README.md)
and [second](evidence/agua-effects-copies-v2/README.md) recovery indexes.
The [history store](evidence/agua-history-copies-v1/README.md) covers
seven earlier failed runs.

The [parent reader and worker draft](evidence/agua-parent-effects-v1/README.md)
adds 12 numeric ticks and reduces both remaining expression memo sites
and four worker cases to sort and array conditions. The [extended draft](evidence/agua-parent-arrays-v1/README.md)
uses the array writes to supply the array condition. The [word read
draft](evidence/agua-parent-word-v1/README.md) adds 14 numeric ticks
through the tag dispatch. The two byte comparisons matched all 124
bytes in the two new segments. The [worker sort key
draft](evidence/agua-worker-sort-keys-v1/README.md) adds proofs for
parameter names, sort inputs and the stamped memo table. The
[joint induction and interval draft](evidence/agua-joint-span-v1/README.md)
includes all of those roots and 26 further numeric ticks. The [combined
worker draft](evidence/agua-worker-joint-params-v1/README.md) reduces
the two remaining parameter routes to initial invariants and temporary
reads. Its 20-root compiler diagnostic verified 3,949 successes, with
seven source errors, one timeout and 43 blocked modules. Lambda
workers also write array 145. The [second trial](evidence/agua-worker-joint-params-v2/README.md)
introduced a live prefix and checked 58 more bytes of the reader.
The [third trial](evidence/agua-worker-joint-params-v3/README.md) passed
the revised array check. The [fourth](evidence/agua-worker-joint-params-v4/README.md)
compiled all six stack modules and verified 3,983 compiles.

The [joint parameter proof](evidence/agua-worker-joint-params-v7/README.md)
compiled with its input hypotheses. The [focused reader](evidence/x64-rom-reader-v4/README.md)
checked all 765 compiles through both character reads. For the matching
execution, scan_trace reaches rom_name + 470 at tick 168 from the miss.
The [integration](evidence/agua-worker-reader-joined-v1/README.md)
revalidated all 4,012 compiles and both dependency passes across 21
targets, with no failed or blocked modules. Restore that older
working directory before direct use. The [108-target kernel audit](evidence/agua-worker-reader-audit-v1/README.md)
checked the earlier 94 targets and the 14 additional roots. All 7,117
libraries were visited once in 6,833.514 seconds, with four empty
assumption categories. Both the joint parameter and scan proofs are
included. Worker invariants, temporary reads and reader installation
remain explicit premises. The [next drafts](evidence/agua-worker-copy-prep-v2/README.md)
use earlier guarded reads and locate the reader's 428 bytes in the
loaded text. They were outside the 108-target request.
The [worker retry](evidence/agua-worker-copy-prep-v3/README.md)
compiled AguaLPendingTempReadSites.both. After separating local
assignments from the continuation, the [reader retry](evidence/x64-rom-copy-prep-v3/README.md)
compiled all 1,559 modules through X64RomMappedPrep.mapped_copy_prep.
The numeric suffix reaches 212 ticks at rom_name +707, before the
stores. The [constructor proof](evidence/agua-worker-copy-loop-v3/README.md)
and [memo proof](evidence/agua-worker-copy-loop-v4/README.md) derive
the sort widths and live memo-slot bound for infer and whnf.
Substitution and lookup requirements and the initial invariants remain.
The [two stores](evidence/x64-rom-copy-loop-v4/README.md) reach tick
229. The [cursor and argument setup](evidence/x64-rom-copy-loop-v8/README.md)
reaches 237. The [mapped call](evidence/x64-rom-copy-loop-v9/README.md)
reaches ca_f_intern_nstr at tick 240 from the first anonymous miss
with the expected return address. This remains a conditional path
under ReaderInputs, base bounds, loaded text and separation.
The [110-target selection](evidence/agua-worker-copy-selection-v1/README.md)
was expanded before execution. The [slice integration](evidence/agua-worker-copy-loop-v7/README.md)
reduces recursive reads to three entry sites. The [numeric call proof](evidence/x64-rom-copy-loop-v10/README.md)
covers internal entries with register arguments, retaining all
exit cases. The [112-target audit](evidence/agua-worker-call-audit-v1/README.md)
passed all 7,186 libraries and the compiler origin review. Keep the
checked build and all five listed compiler origins live. The next reader step is
to instantiate the numeric call for intern_nstr at the current state,
including the exact loaded image, argument, heap, stack and fuel
conditions. The compiler theorem still allows exhaustion.
The [next worker and interner drafts](evidence/agua-worker-rule-nstr-selection-v1/README.md)
are outside this request. Their joint source selection adds twelve
modules. Use the checked 7,186-module build as the compiler origin.
The drafts have no compile or kernel credit.
The [combined selection](evidence/agua-worker-nstr-return-v1/README.md)
has been extended before execution. It includes the twelve drafts and eleven new
sources on the replacement reads and the first string return. The PIE
bytes and hash constants match. The machine outcome still allows
exhaustion.
Start with the [40-source diagnostic](evidence/agua-worker-nstr-entry-v1/README.md)
for the guarded entry and list producers. The [remaining two
drafts](evidence/agua-worker-nstr-guard-v1/README.md) include the
phase-A handoff and typed list observation.
The [first compiler result](evidence/agua-worker-nstr-entry-v1/README.md)
verified 17 new compiles. The [second](evidence/agua-worker-nstr-entry-v2/README.md)
verified nine more. The [third request](evidence/agua-worker-nstr-entry-v3/README.md)
compiled five more. The [fourth](evidence/agua-worker-nstr-entry-v4/README.md)
compiled the mapped guard and return on one execution. The reached
outcome can still be machine exhaustion. The [fifth](evidence/agua-worker-nstr-entry-v5/README.md)
compiled all 4,065 modules, including the 40 new ones. Use it alongside
the 7,186-library audit for the handoff and typed observations.
No new kernel credit yet. Before rechecking the entire v1 tree or using it
directly as a compiler origin, [restore its duplicate working
objects](evidence/agua-worker-guard-copies-v1/README.md).
For the three later failed trials use the [second recovery
index](evidence/agua-worker-guard-copies-v2/README.md) before
checking their complete working trees. This freed 1.12 GB.
All original compiler inputs and outputs, the checked 7,186-library
build, its five origins and the successful fifth trial remain live.
The [eleven-instruction return](evidence/x64-rom-eq-return-v3/README.md)
also compiled. It carries the four saved traversal slots to
rom_names_to on success, preserving the exhaustion alternative.
The [twelve list modules](evidence/agua-worker-list-stores-v2/README.md)
compiled in two attempts. The [repaired vector tail](evidence/x64-rom-tail-focus-v1/README.md)
and [paired selection](evidence/x64-rom-pair-report-v8/README.md)
passed all 1,702 compiles and both grouped reports for 99 names.
The [check_a return selection](evidence/x64-rom-check-return-v6/README.md)
extends them with the list, sibling calls, return slots, frontend,
installation, compaction and both normal exits. All 1,787 compiler
results and four reports for 593 distinct names passed. The [mapped
comparison](evidence/x64-rom-check-agreement-v2/README.md) adds the
reserved return and setup derivations, fuel comparison and classified
exits. The [numeric guard](evidence/x64-rom-guard-prefix-v1/README.md)
extends it to 1,809 modules, 23 targets and six closed reports for 663
names. The [mapped stores](evidence/x64-rom-store-prefix-v4/README.md)
extend this to 1,817 modules, 25 targets and 702 names in seven closed
reports. At 10,928 steps the original stream reaches ca_enter.
The [mode and dispatch proof](evidence/x64-rom-check-a-prefix-v2/README.md)
adds 29 steps to ca_f_check_a. Its 1,822 modules include 27 targets
and eight closed reports for 743 names. Keep the earlier return
case for a target inside the mapped text.

The [worker report](evidence/agua-worker-rules-audit-v5/README.md)
compiled all 6,345 modules. Its 618 queries cover 177 files, including
the two conditional call effects under the rule-history premise.
The log, receipt and independent query reconstruction matched.
The [rule-history extension](evidence/agua-worker-rule-histories-v1/README.md)
adds 44 names in one closed query, for
6,346 modules and 25 targets. Derive the required source histories,
allocation bounds and preservation to handoff. Keep all earlier worker
and x64 targets in the combined audit.

The [shutdown kernel audit](evidence/main-stop-contention-kernel-v1/README.md)
passed 28 targets, 1,747 libraries and 3,502 actual inputs.
All four assumption categories were empty. Preserve the compiler
origin and the recursive evidence. This result concerns the modeled
shutdown schedule.

The [combined audit plan](evidence/agua-worker-eq-audit-v1/README.md)
selects all 7,634 receipts for 167 targets. Before using the superseded
worker rules v1–4 or store prefix v1–3 trees directly, restore their
[duplicate working copies](evidence/agua-worker-copies-v6/README.md).

The [combined compiler run](evidence/agua-worker-pins-build-v3/README.md)
passed all 6,688 modules and 59 targets, preserving the earlier
worker and x64 targets.
The 15 closed commands cover 1,605 names. The direct signed-address
proof compiled in 2.106 seconds under the original policy after a
300-second timeout. Use the same equality elimination on similar
decoder proofs.

The [presize retry](evidence/agua-worker-presize-build-v2/README.md)
passed 6,703 modules and 65 targets. Its 20 closed commands cover
1,715 names. The sum proof now decomposes interpreter steps with
an abstract continuation. It compiled in 17.479 seconds after
a 300-second timeout, with all statements unchanged. Use the successful
retry for further work. Follow the actual stream from the first
rom_names_to call through the anonymous miss, preserving earlier
targets. Prove Live and Published across the other publishers.

For further grouped reports, the [extension verifier](evidence/rocq-report-extension-v1/README.md)
reproduced the exact preview and all 20 presize compiler results.
Pass a pinned previous coverage record and a reviewed new roster.
Keep every earlier compiler result and check the full graph on retries.

The [180-target recursive request](evidence/agua-worker-presize-audit-v2/README.md)
preserves the earlier 167 and 174 target selections. It stopped on
the live memory reserve with 481 library starts. The [retry](evidence/agua-worker-presize-audit-v3/README.md)
kept the same graph and limits and passed. All 7,664 libraries were
checked exactly once. The 15,336 pinned inputs, original compiler
receipts, progress snapshots and four empty assumption categories
were verified. The [subset comparison](evidence/agua-worker-presize-audit-v3/subsets.json)
matches all six earlier source selections. Keep the successful
audit and its four compiler origins available. Use its verified
objects for the next reader and worker compiles. This result leaves
the first-miss alignment, other publishers, the rest of
checker execution and the final correspondence obligations open.

The [next reader and worker selection](evidence/agua-worker-first-miss-build-v1/README.md)
projects 195 joint targets. The [second build](evidence/agua-worker-first-miss-build-v2/README.md)
compiled the numeric path to the first anonymous miss.
The [third](evidence/agua-worker-first-miss-build-v3/README.md) checked
the worker ROM bound. The [fourth](evidence/agua-worker-first-miss-build-v4/README.md)
compiled the physical result and status proof, then encountered a
restore index error and a refused worker command. No new recursive
audit yet. Keep v3 and v4 available. Before full historical inspection
or direct use of v1 or v2, [restore the duplicate
objects](evidence/agua-worker-first-miss-copies-v1/README.md) from
the retained 180-target audit.

The [six x64 roots](evidence/x64-reply-trace-v4/README.md) compiled with
all 406 queried names closed, including the mapped checker return and
the conditional unique endpoint when the target was initially absent.
The [full retry](evidence/agua-worker-first-miss-build-v5/README.md)
reused 6,788 compiles but failed in write_record. See the
[isolated repair](evidence/agua-rule-rom-ci-focus-v1/README.md).

The [sixth attempt](evidence/agua-worker-first-miss-build-v6/README.md)
checked the dispatch proof. The [seventh](evidence/agua-worker-first-miss-build-v7/README.md)
checked all 6,791 compiles and 30 closed reports covering 2,249 names.
The ROM rows now supply the header premise for reached successful env_push
calls, given both initial invariants. The next [195-target
selection](evidence/agua-worker-first-miss-audit-v1/comparison.json)
includes the unchanged 180-target graph and the additions for the mapped
reader and worker publication. Compiler checks alone give no recursive
or full correspondence result.

This instance uses a [sparse checkout](evidence/historical-checkout-v3/README.md)
for 550 historic archives beyond the [earlier layer](evidence/historical-checkout-v2/README.md)
of 115 historical Rocq logs and 33 historical archive parts.
The working tree and Git hashes matched for every file. Use the linked
restore instructions before an affected historical review, native
archive extraction or full checkout audit. The local setting does
not change a fresh clone.

For the private cache of 157 planner input pairs, use the
[lossless index](evidence/rocq-plan-inputs-v1/README.md) before
reading any of those raw cache paths. The build-local plans remain
available for ordinary retries.

Before rechecking the full working trees of paired ROM v1–6,
use the [paired recovery index](evidence/x64-rom-pair-copies-v1/README.md).
Keep v7, v8, the worker-call audit and all original compilation
inputs, outputs and receipts available.

Before historical inspection of Main reachable v1 or race v1, use
[the recovery index](evidence/main-stop-diagnostic-copies-v1/README.md)
for 3,431 duplicate objects. Preserve Main acquired v4 as their source.
For source pending v2–v3 and x64 main call v1 use the
[source index](evidence/rocq-superseded-copies-v4/README.md). For
interrupted verdict v6–v8 use the [interruption index](evidence/rocq-superseded-copies-v5/README.md).
Both require the worker-reader audit. For Eq return v1–v2 and worker
list stores v1 use the [worker index](evidence/agua-worker-eq-copies-v1/README.md)
and keep the worker-call audit. All nine trials retain their original
command inputs, outputs and failures. Their combined storage savings
were 1.29 GB.

For historical inspection of any of the [45 closed compiler
trials](evidence/rocq-staged-sources-v1/README.md), restore the
[reuse markers and summaries](evidence/rocq-reuse-review-v1/README.md)
first, then the staged sources. The metadata pass recovered another
1.18 GB. This also applies before reviewing the original coqdep
paths or selecting those directories as compiler origins. The shared
storage operation recovered 2.39 GB of filesystem space. A [second
index](evidence/rocq-staged-sources-v2/README.md) covers staged
sources from 27 earlier failed startup and branch trials. Restore
their [second metadata selection](evidence/rocq-reuse-review-v2/README.md)
before the staged sources and any earlier object recovery or historical
review. The second index freed 1.25 GB and the metadata pass recovered
another 0.54 GB.
For the [32 later compact retries](evidence/rocq-staged-sources-v3/README.md),
restore the selected staged sources before earlier object recovery or
historical inspection. This includes the previous worker guard, Eq
return and list runs used at launch by the retained diagnostics.
For the [21 full-archive trials](evidence/rocq-staged-sources-v4/README.md),
restore the selected staged sources before historical inspection or
object recovery. The generation 4 plan retains direct compiler inputs.
For live inspection of superseded object caches, check
[the shared cache restore step](evidence/rocq-cold-cache-v1/README.md)
for the nine affected stores and the [worker cache restore step](evidence/rocq-cold-cache-v2/README.md)
for worker copy indexes v3–v5. See the refused [Agua](evidence/agua-effects-working-copies-v1/README.md)
and [Main](evidence/main-stop-acquired-copies-v1/README.md) requests,
worker retries [1–3](evidence/agua-worker-copies-v1/README.md),
[4–9](evidence/agua-worker-copies-v2/README.md) and
[10–12 and focused reader retries](evidence/agua-worker-copies-v3/README.md),
[worker and copy diagnostics](evidence/agua-worker-copies-v4/README.md),
[slice and cursor trials](evidence/agua-worker-copies-v5/README.md),
and the HOL [row 145](evidence/hol-log-storage-v2/README.md) and
[row 153](evidence/hol-log-storage-v3/README.md) and
[row 115 observer](evidence/hol-log-storage-v4/README.md) and
[row 121 observer](evidence/hol-log-storage-v5/README.md) failure logs.
Before inspecting older full working trees, recover the
[Agua audit objects](evidence/agua-audit-object-storage-v1/README.md)
for the linked, ordered, open-combined and boot audits and the
[HOL diagnostic products](evidence/hol-diagnostic-storage-v1/README.md)
for the 66 listed trials as needed. Each index gives the pinned
manifest digest, the recovery procedure and the applied counts.
Before selecting the failed Race v2, Drain v1 or Verdict v5 builds as
direct origins, restore [these copies](evidence/main-closed-copies-v1/README.md).
The [superseded compiler index](evidence/rocq-superseded-copies-v1/README.md)
covers 61,315 reused objects in 15 older compile-only diagnostics.
The [second index](evidence/rocq-superseded-copies-v2/README.md)
covers 12,999 additional copies from the earlier joined build,
worker constructor, reader scan and three copy diagnostics.
The [third index](evidence/rocq-superseded-copies-v3/README.md)
covers 11,429 further copies from seven earlier compiler trials.
Restore any affected directory before using it directly. Retain the
live 7,117-library kernel audit as their recovery source. Archived
evidence and the current compiler origins remain intact.

For the five failed pin, concrete and combined diagnostics see the
[manifest recovery instructions](evidence/agua-pin-copies-v1/README.md).
The complete 6,237-module audit remains available as a compiler origin.
For the older failed compiles see the [second reversible
cache](evidence/agua-branch-copies-v1/README.md) before checking
intermediate object paths.

The [startup trial](evidence/agua-startup-recovery-v1/README.md) verified
the 23 compact archive parts. On the current instance the older failed
retries have a [reversible cache](evidence/agua-startup-copies-v1/README.md).
The successful twelfth build and the combined compiler origin stay live.

For the seven superseded HOL failures on this instance, see the
[verified log recovery instructions](evidence/hol-log-storage-v1/README.md)
before rechecking their original directories. The complete logs remain
in their tracked archives.

The [cold Linux rebuild](evidence/linux-cold-rebuild-v1/README.md) matched
all 9,733 pinned tool files, recovered four compiler origins and restored
the archived HOL and layout inputs. It preserves the initial Topkg
annotations and the exact commands used to reproduce them.

The matching-pin theorem starts from a physical ABI call with loaded,
separated code and nonnegative load bias b with b + 2,383,197 below 2^64.
It covers the 21,375-byte comparison with arbitrary suffixes, all three
conditional updates, the return and the next CALL. The 1,819-function
source interpreter retains fuel exhaustion and continues with the vector
guard and first rom_names_to call on the updated heap. See the [presize
inspection](evidence/x64-presize-artifact-v1/README.md) and [instruction
and compiler trials](evidence/x64-presize-body-artifact-v1/README.md).
The earlier theorem covers short and mismatched pins up to ca_error.
The [reader extension](evidence/x64-anonymous-v1/README.md) reaches
intern_nanon after the first two ROM tags under the stronger bound
b + 2,437,594 below 2^64. Its [byte inspections](evidence/x64-rom-names-artifact-v1/README.md)
cover the three additional loaded regions. The [first insertion trials](evidence/agua-loaded-anonymous-v1/README.md)
cover the source miss and four writes, pending recursive checking.
The [whole-image comparison](evidence/x64-whole-layout-v1/README.md)
aligns 206,894 instructions with the PIE. The [recursive decoder audit](evidence/x64-checked-layout-v1/README.md)
checked all 453 chunks separately. The [literal comparison](evidence/x64-elf-metadata-v1/README.md)
matched the 1,132,694 text bytes and three metadata slices with the ELF.
The [569-module link build](evidence/x64-linked-checker-v1/README.md)
compiled the global index, ca_start address, exact ordered chunks,
relocation, numeric execution and ELF mapping. The later verdict
audit includes that entire selection. Whole-driver integration remains open.
The separate matching trace stops before the body of intern_nanon.
The [combined driver build](evidence/agua-loaded-elf-driver-v4/README.md)
compiled the first 1,323 modules, including all 57 code batches,
all 57 inlining batches, the global link and the loaded driver.
Two attempts at the verdict theorem reached the five-minute limit.
The [general reply proof](evidence/agua-loaded-elf-driver-v6/README.md)
then compiled in 3.16 seconds. All 1,333 [compiler records](evidence/agua-loaded-elf-driver-v6/check-origins.log)
passed inspection. The [recursive check](evidence/agua-loaded-elf-driver-v7/README.md)
was interrupted after at least 4,700 seconds. Its 46,242 saved samples
and all 2,673 requested inputs were checked after reconnection. The
kernel receipt and final result are absent for that attempt. The
larger verdict audit below covers the same 1,333 modules.
The [source error audit](evidence/agua-source-aborts-v2/README.md)
checked all abort sites and the 1,520-function no-verdict set.
The [pending source build](evidence/agua-source-pending-v4/README.md)
compiled all 1,040 modules and the [main CALL build](evidence/x64-main-call-v2/README.md)
compiled 423, including the embedded ELF pin layout. Both selections
are covered by the later verdict audit. The [combined plan](evidence/agua-pending-verdict-v5/README.md)
adds preservation and execution of the two register moves following
the return from the checker. The [extended build](evidence/agua-pending-verdict-v9/README.md)
compiled all 2,013 modules through the JE in print_verdict. With the
constructed pre-call state, the accept branch is taken exactly when
RDX differs from W 1 at checker return and CompletedPending holds.
All 47 instruction bytes after return match the ELF. The [recursive
audit](evidence/agua-pending-verdict-v10/README.md) passed all seven
targets and all 2,013 modules in 6,245 seconds. The four assumption
categories are empty. Startup, output and exit remain open.
The [output request plan](evidence/agua-elf-print-request-v2/README.md)
adds 37 modules to the verdict selection. It follows the signed job
test, sequential path, checker reply, output CALL and indirect jump.
The data checks matched all 160 reasons, eight strings, PLT symbols,
versions and relocations. The [combined plan](evidence/agua-elf-request-rows-v2/README.md)
includes the [installer branch](evidence/agua-elf-install-branch-v1/README.md)
and links the same output request to the prepared declaration reads
and malformed inputs. The [frame extension](evidence/agua-elf-return-slot-v1/README.md)
keeps main's return address across the checker and output stack writes.
The [new file witness](evidence/agua-elf-request-image-v1/README.md)
reconstructs the image from the checker slices, 345 shorter pieces
and unchanged background bytes. All 2,711,704 bytes matched. The
[grouped plan](evidence/agua-elf-request-group-v1/README.md) retains
all 21 theorem names in a single assumptions query over the linked
checker. The [sequential return draft](evidence/agua-elf-main-return-v1/README.md)
adds five files to that selection. It gives the output bytes and
return statuses under an explicit external service contract. The
[first compile](evidence/agua-elf-main-return-v1/diagnostics.json) added
15 modules and exposed a branch rewrite that blocked another 31.
[Retry](evidence/agua-elf-main-return-v2/README.md) confirmed the
test equality and timed out in the low-word proof. The
[diagnostic plan](evidence/agua-elf-output-local-v1/README.md)
separates the 32 extensions independent of AguaLNumericChecker
from the 15 needing it. [All 461 modules](evidence/agua-elf-output-local-v5/README.md)
in this selection compiled and passed origin checks. The
[full build](evidence/agua-elf-main-return-v5/README.md) now compiles
all 2,060 modules. Both grouped compiler queries report closure for
25 claims across the prepared sequential execution and conditional
return to the caller. The [decoded foreign RET](evidence/agua-elf-return-trace-v1/README.md)
extends this to 2,062 compiled modules. The [recursive audit](evidence/agua-elf-return-trace-v2/README.md)
passed all ten targets in 6,651 seconds. All four assumption categories
are empty. This covers a service-conditional return and an uninterrupted
example with two redirected RETs that do no printing. Startup, real
services, parallel execution and full checker correspondence remain open.
The [linked frontend retry](evidence/agua-elf-linked-queue-v3/README.md)
compiled all 5,511 modules, including the accepting print arguments
with a unique typed queue and the observed phase B calls. It reused
5,508 compiles from the [earlier build](evidence/agua-elf-linked-queue-v2/README.md).
The combined audit below covers every module. On a clean machine use
`python3 -B verification/cloud/restore_rocq_origins.py agua --linked`
to trial the queue and return origins together. See the
[restore instructions](evidence/agua-elf-linked-queue-v2/README.md#recovering-the-compiler-receipts)
before publishing the recovered files or reusing any objects.
The [HOL diagnostics](evidence/hol-whnf-trials-v1/README.md)
cover nine proofs in row 114. The [comparison trials](evidence/hol-comparison-focus-v1/README.md)
passed all six proofs in row 115 and reached SOURCE_KNOT_PROOF_TYPE_MONOTONE
in row 116. The [direct comparison repair](evidence/hol-irrelevance-focus-v1/README.md)
passed all 17 proofs in rows 115 and 116 in isolation. The
[projection diagnostic](evidence/hol-structural-focus-v1/README.md) also
passed all six proofs in row 118. The [next diagnostic](evidence/hol-post-116-focus-v1/README.md)
passed all four row 117 and six row 118 exports, then stopped at the row 119
tower definition. The [batched diagnosis](evidence/hol-major-focus-v1/README.md)
passed all nine row 119 exports on the third trial. The
[iota diagnostic](evidence/hol-iota-focus-v1/README.md) then passed all
24 exports in rows 120 to 122. The [core trials](evidence/hol-core-focus-v1/README.md)
then passed the selected and prepared iota simulations, exact arity and
application join. Trial C had two failures in rows 124 and 125, three
blocked targets and an unfinished row 126 search at the time limit.
Trial D completed 21 of 24 focused proofs, with failures at 125:9 and
126:6 and the final 126:7 blocked. [Trial E](evidence/hol-core-focus-v1/review-e.json)
passed all 24 in 43.806 seconds with all 701 events verified.
The [extension](evidence/hol-rows-111-166-v1/README.md) includes the
passing tactics and the outstanding WHNF memo proof. The disk guard
stopped staging before the first proof command. The two Lean
distributions are temporarily stored as their verified local archives.
Run `python3 -B verification/cloud/install-native-tools.py` before native
compilation to restore both original inventories. The [full retry](evidence/hol-rows-111-166-v2/README.md)
loaded the repaired modules through row 126 and stopped in the
initializer for row 127 with `find_term`. The [core loop diagnostic](evidence/hol-loop-focus-v1/README.md)
passed the first seven row 127 exports. The structural memo wrapper
still requires complete replay. The [batched diagnostic](evidence/hol-batched-focus-v1/README.md)
shares 191 prerequisites across 40 targets in rows 128–133. Trial E
ran to the end of the selection with 27 focused successes, six failures
and seven blocked targets. Trial G passed all 40 and all 687 events
in 64.790 seconds. The [full replay](evidence/hol-rows-111-166-v3/README.md)
loaded the WHNF memo wrapper and equality units through row 133.
It stopped in row 134 with unsolved goals. The failure review
verified all 23 receipts and 3,243 inputs. The [equality trials](evidence/hol-equality-focus-v1/README.md)
then tested 17 targets in rows 134–137. Trial D passed all 716
events in 67.393 seconds. The [next extension](evidence/hol-rows-111-166-v4/README.md)
retains those passing tactics and adds six structural memo and knot
proofs for full replay. Two more diagnostics passed all 37
[walk targets](evidence/hol-walk-focus-v1/README.md) and all 14
[field targets](evidence/hol-fields-focus-v1/README.md) in 48.759
seconds combined. The same extension now includes 75 reversible
tactic edits in rows 138–156. Its [integrated replay](evidence/hol-rows-111-166-v4/README.md)
loaded rows 111–144 and stopped at row 145. The driver monitor
recorded the exit across a disconnect, and the independent review
verified 23 receipts and 3,245 inputs. The [next replay](evidence/hol-rows-111-166-v5/README.md)
supplies both arguments in three applications of the shared simulation
theorem in rows 145–146. It loaded through row 152 and stopped at
`Source_choice_values` in row 153. The [choice diagnostic](evidence/hol-choice-focus-v1/README.md)
reproduced four goals for two branches. Grouping the proof after
CONJ_TAC with two parentheses made all three focused targets pass.
The [longer diagnostic](evidence/hol-choice-through-reduce-v1/README.md)
passed all 58 slots in rows 153–166. The [integrated run](evidence/hol-rows-111-166-v6/README.md)
loaded all 56 sources but failed in the observer at declaration 17,
SOURCE_CACHED_LIFT_FUELED. The [focused declaration check](evidence/hol-open-site-focus-v1/README.md)
passed the open-site comparison in both directions. The [integrated
replay](evidence/hol-rows-111-166-v7/README.md) then loaded all sources,
emitted 320 exports and 42 declarations and stopped at declaration 43,
SOURCE_BULK_RESIDUAL_HEAD. Its fresh quotation has two independent
type variables. The [next replay and independent review](evidence/hol-rows-111-166-v8/README.md)
passed all 56 sources, 320 closed exports, 154 declarations, three
types and six witnesses. Registration now reaches row 166.

The [ordered worker plan](evidence/agua-ordered-workers-v1/README.md)
selects nine targets together. The forecast found 5,836 matching receipts
and 146 modules for compilation. The selection includes the
[whole queue selection](evidence/agua-elf-worker-selection-v1/README.md),
[pending visibility](evidence/agua-visibility-v1/README.md),
[open level comparison](evidence/agua-guard-open-levels-v1/README.md),
[level cache](evidence/agua-level-cache-v1/README.md)
and [shared region setup](evidence/x64-main-region-v1/README.md).
These sources were prepared after launching the 5,535-module audit
and are outside that kernel request.

The [3,023-module build](evidence/agua-pending-worker-v2/README.md)
compiles the [unique typed queue](evidence/agua-pending-block-check-v2/README.md)
given Handoff and OrderedChecks, its [source translation](evidence/agua-pending-rich-queue-v2/README.md),
and the [recorded phase B calls](evidence/agua-pending-value-calls-v2/README.md).
The worker result relies on explicit simulations of those calls.
The [new caller edges](evidence/agua-pending-block-check-v1/README.md)
follow compatible open and fstat returns. The real services remain open.
The [reachable calls](evidence/agua-pending-core-calls-v1/README.md),
[guard drafts](evidence/agua-pending-guards-v1/README.md) and
[mmap return path](evidence/x64-main-map-return-v1/README.md)
are covered together by the [combined compiler selection](evidence/agua-guards-and-map-v1/README.md).
It includes the later guard frames and tracking of the live decode.
[The register rewrite](evidence/agua-guards-and-map-v3/README.md)
cut the timed out flag proof to 1.859 seconds. The
[guard retry](evidence/agua-guards-and-map-v4/README.md) compiled
all 3,200 modules with 3,193 reuses. The
[combined recursive audit](evidence/agua-linked-audit-v1/README.md)
passed all 48 targets and 5,535 project modules in 6,825.50 seconds.
All four assumption categories are empty. The inspection confirmed
11,077 request inputs and 65,217 resource samples. The subsequent
[x64 audit](evidence/x64-main-read-local-v4/README.md) passed all 506
modules for the fallback, read and region paths. A separate
[worker retry](evidence/agua-worker-core-local-v4/README.md) compiled
all 3,528 modules. The [block build](evidence/agua-worker-block-local-v1/README.md)
also compiled ten new modules. The [joint selection](evidence/agua-ordered-workers-v3/README.md)
compiled all 5,982 modules. A [combined recursive audit](evidence/agua-ordered-audit-v1/README.md)
passed all 57 targets, 6,002 modules and 12,011 verified inputs with
four empty assumption categories. A live visit starts with scratch open,
which conflicts with the old constructed level-state premise. Do not use
that conditional result as a proof of a worker execution. The
[three draft patches](evidence/agua-buffered-open-draft-v1/README.md)
and [combined compiler selection](evidence/agua-loaded-startup-v1/README.md)
target this problem separately. The [seventh compiler run](evidence/agua-loaded-startup-v7/README.md)
checked the contradiction directly with a closed assumptions report.
The [twelfth compiler selection](evidence/agua-loaded-startup-v12/README.md)
passed all 3,826 modules, including the pin, pool, worker and slice
proofs. These compiler receipts predate the
[open-worker migration](evidence/agua-open-startup-all-v1/README.md).
The [iota trials](evidence/hol-iota-focus-v1/README.md) passed all 24
focused exports for HOL rows 120 through 122. Registration still ends
at row 110.
[Ordered recovery](evidence/agua-ordered-recovery-v1/README.md) verifies
the ten new compiler batches with their original parents. Use the
`agua --ordered` option to include the earlier audit and main continuation.

The [2,136-module build](evidence/agua-pending-block-stores-v1/README.md)
includes the EREC copy loops and [job option comparison](evidence/agua-pending-ind-residual-v1/README.md)
through the conditional open request. Together with the 2,722-module
source selection below, 2,851 distinct modules have compiled. The
expanded set still needs recursive checking.

The [2,117-module build](evidence/agua-pending-erec-suffix-v9/README.md)
compiled all 22 targets, including the prepared tail, the queue
history, physical promotion bounds, both prologue proofs and argument
selection. The [comparison branches](evidence/agua-pending-erec-suffix-v3/README.md)
follow a compatible external return to the strtol request or the
no-option branch. The [hint loop](evidence/agua-elf-advise-loop-v1/README.md)
starts at successful region setup and covers 180 requests under a service
contract. The intervening setup and actual service implementations
remain open. The larger build has no recursive audit yet.

The [source-row selection](evidence/agua-pending-source-match-v2/README.md)
derives handle bounds from actual physical reads in the prepared
rows. Use this selection before [the frontend join](evidence/agua-elf-queued-rows-v1/README.md).
The latter draft needs replanning against the revised row proofs.
The [receipt forecast](evidence/rocq-reuse-forecast-v1/README.md)
identifies shared dependencies before starting builds. It runs no proof jobs.

The [cache and native-reduction diagnostic](evidence/hol-cache-native-trials-v1/README.md)
prepares rows 111–113 together. The extension stages a local reversal
proof for row 115 while preserving the original source providers.

The [stage 2 HOL replay](evidence/hol-linux-stage2-single-v5/README.md)
extended the mathematical prefix from 342 to 373. The
[stage 3 review](evidence/hol-linux-stage3-single-v1/README.md) accepts
32 further sources, bringing the prefix to 405. All 129 new exports
and 19 declaration bodies matched. Three axioms and 34 rewrites remain
unchanged. The [recursive promise plan](evidence/hol-linux-stage3-single-v1/knot-inventory.json)
has 1,353 sources beyond this prefix, including 13 target modules.
The [first attempt](evidence/hol-linux-knot-65-111-v1/README.md) needed
arithmetic support. The [second](evidence/hol-linux-knot-65-110-v2/README.md)
compiled 46 sources but was interrupted during live replay.
[Isolated trials](evidence/hol-worker-trials-v1/README.md) found and
repaired a lost lookup equation in row 75. The 26 selected proofs and
53 arithmetic sites passed. The [third run](evidence/hol-linux-knot-65-110-v3/README.md)
replayed the prefix and reached row 69 before the 1,200-second wall
limit. A revised case split retains a needed equation. Nine exact
propositions now pass in isolation. So do the [six cache read
proofs](evidence/hol-cached-reads-trials-v1/README.md) and [eight bulk
traversal proofs](evidence/hol-cached-bulk-trials-v1/README.md).
The [set library trial](evidence/hol-sets-trials-v1/README.md) and
[isolated registration audit](evidence/hol-set-audit-trials-v1/README.md)
cover prerequisites beyond row 110. The [fourth run](evidence/hol-linux-knot-65-110-v4/README.md)
passed row 69 and was stopped manually during a costly search in row 70.
The five selected memo-lane proofs, four row 73 proofs and both
[row 88 cache updates](evidence/hol-memo-updates-trials-v1/README.md)
passed in isolation. The [leaf and spine trials](evidence/hol-leaf-spine-trials-v1/README.md)
also passed after the lookup, unfolding and spine changes.
The [fuel tests](evidence/hol-knot-fuel-trials-v1/README.md)
passed all four selected statements. The [chained inference test](evidence/hol-chained-spine-trials-v1/README.md)
passed 99 statements through spine decomposition, including the repairs
for rows 84, 103 and 105. The [application, binder and cached trials](evidence/hol-chained-application-trials-v1/README.md)
passed 108, 103 and 137 statements in isolation. The [call simulations](evidence/hol-chained-calls-trials-v1/README.md)
passed ten, including all five row 95 proofs. The [application and initial binder trials](evidence/hol-chained-grade-trials-v1/README.md)
passed 145 and 107 statements respectively, including all ten proofs in
row 106. The [binder and inference dispatch trial](evidence/hol-chained-dispatch-trials-v1/README.md)
passed 226 statements through both inference bodies. Prerequisites
overlap. The [combined replay](evidence/hol-linux-knot-65-110-v5/README.md)
passed the memo lanes and stopped at row 76 in Source_split_view.
The [split and indexed reader trial](evidence/hol-chained-split-trials-v1/README.md)
then passed all 26 selected statements through row 78. The next
[combined replay](evidence/hol-linux-knot-65-110-v6/README.md)
passed through row 85 and stopped at Source_fuel_run_composition
with an unsolved goal. The [fuel and cache trial](evidence/hol-chained-effects-trials-v1/README.md)
then passed all 33 statements in 24.24 seconds. The [seventh run](evidence/hol-linux-knot-65-110-v7/README.md)
passed the previous failure and reached row 89. A search inside
Source_cached_memo_wrappers reached 3,935,449 inferences before
manual stop. All 26 command receipts and the stop were checked.
The next replay retains the first two completed RUN proofs
and replaces the two FROM_BODY tactics with direct applications
of the cache hit and store equations. The theorem quotations are
unchanged. All 92 static tests passed and preparation reproduced
46 sources, 288 exports, 102 declarations, four types and 26 commands.
The [eighth run](evidence/hol-linux-knot-65-110-v8/README.md)
passed all four memo proofs and continued through row 103.
It stopped with unsolved goals in Source_bulk_inference_frames.
The [isolated repair](evidence/hol-chained-frames-trials-v1/README.md)
passed all 36 statements. The [ninth replay and review](evidence/hol-linux-knot-65-110-v9/README.md)
passed through row 110. All 288 exports, 102 declaration equations,
four new types and eight witnesses matched. The [row 166 review](evidence/hol-rows-111-166-v8/component-review.json)
extended the mathematical prefix from 451 to 507. The [row 197 review](evidence/hol-rows-167-197-v1/README.md)
extended it to 538. The [row 286 review](evidence/hol-rows-198-286-v1/README.md)
extended it to 627. The [row 355 review](evidence/hol-rows-287-355-v1/README.md)
extended it to 696. The [row 567 review](evidence/hol-rows-356-567-v2/README.md)
extended it to 908. The [scheduled review](evidence/hol-rows-568-715-v3/README.md)
reached 1,052. The [decoder review](evidence/hol-rows-716-1001-v3/README.md)
reached 1,338 mathematical sources including 943 through row 602.
The [history replay and independent review](evidence/hol-rows-1002-1128-v3/README.md)
cover **1,469 of 1,758** mathematical sources with 289 remaining.
Rows 603, 604, 606 and 612 now complete the prefix through row 1128.
The next scheduled row is 1129. Keep all nine reviewed builds.
The current review digest is `e31098d1b19f8bace83446fe814c708a8a020ee2a76c21240f0f5c2fae43ea1f`.

| Build under `/workspace/.proof-native/` | Reviewed result SHA-256 |
| --- | --- |
| hol-linux-knot-65-110-v9 | `a3eb0eed1d24e52fc251588e99aacf10ea75001143276c0e506bf526ea64efd9` |
| hol-rows-111-166-v8 | `8e91b39bb52c303eba1396aed8ce5109a92756a958764db0f1b052b6206dea5d` |
| hol-rows-167-197-v1 | `cb7287bd77aded3dd06820bf6d632b49c5901aa2b51948050818a8493d47ad42` |
| hol-rows-198-286-v1 | `393bc17bfa040b60ead8c8c66f15d27a26a32aeabd54d6f59d3fb0788c6e8997` |
| hol-rows-287-355-v1 | `6678900ac8cec6c160f8d8a75868e00751561d67a6781ef590057d9e3f3a3366` |
| hol-rows-356-567-v2 | `2b313825a8239a44d9a581de83a55e59905d23f9dd123d8629761f973fc0ea24` |
| hol-rows-568-715-v3 | `2ccf0a4f2f74b9090a6226f0c29f436783bd02f9f6f00b2618803b7ff1c8713c` |
| hol-rows-716-1001-v3 | `6468eabf79dc25d1e1b5543dab689dce5bbf4feaf40f57b432cab49a39cdf3e1` |
| hol-rows-1002-1128-v3 | `8e532ac66afcc1723dc8dbab13a9f77e9c2a849a7c10a5fc3eeff5c94027366d` |

The [row 166 component review](evidence/hol-rows-111-166-v8/component-review.json)
has SHA-256 `ace94d03b6b4fd32c3932f9b538289f614dc80abaaa5d2aa64fb4ae89fbe193c`.

[OCaml compilation](replay_hol_knot.py) groups up to 16 adjacent
files with identical arguments, including all opens, search paths
and parser options. The bootstrap, observer, terminal and three
link and runtime steps stay separate. Each receipt binds every
input and all output pairs. The independent checker regenerates
the same argument vectors. Failed groups confer no reusable pairs.
The planned command counts for rows 65–110, 111–166 and 167–567
fell from 53, 66 and 407 to 26, 23 and 341 respectively. These
are schedule counts. The replay and registration checks still
run on every initializer.

The [next replay planner](hol_knot_extension.py) selects rows 111–166
and 320 exports. With the predecessor's reviewed result digest it
reconstructs rows 65–110 and reuses the 49 authenticated object pairs.
It replays their initializers in the same HOL process and compares
the complete earlier audit stream. The finite-set audit records both
sides of the transition, compared against adjacent bootstrap states.
The three new datatypes require six exact witnesses. The dry run and
tests have passed. There is no proof credit for the preview.

```sh
python3 -B verification/cloud/hol_knot_extension.py --build /workspace/.proof-native/hol-linux-knot-111-166-v1
```

For execution add `--predecessor` with the reviewed row 110 build
directory and `--result-sha256` with its verified result digest, then
`--execute`. For independent reconstruction use `--check` instead of
`--execute` with the same remaining arguments. Use a fresh directory
for each execution. The [row 166 preview](evidence/hol-linux-knot-65-110-v9/next-preflight.json)
validated the reviewed row 110 result as its predecessor.

The [source preview after row 166](hol_knot_after.py) covers up to
401 further sources. Run `python3 -B verification/cloud/hol_knot_after.py --last 567`
to check 1,580 exports and 222 declarations against the planned
predecessor and generate the observer in memory. The default last
row of 197 selects 31 sources. Row 167 adds a parser abbreviation.
Its [observer](hol_knot_abbrevs.py) checks the entire abbreviation
registry after each load, all 25 accessors and the constructor's
product layout. The [parser check](hol_knot_after_render.py) requires
a reversible map of the 25 distinct generated variables. The selector
also handles four direct exports outside arrays, five name collisions
and the 15-field datatype at row 534.

The [pin replay runner](hol_knot_pins.py) reconstructs both earlier
command chains and checks the exact bootstrap and 182 loaded pairs
before appending this segment. The full preview has 341 commands
and 401 new sources. No earlier proof initializer is skipped.
The audit compares all prior observations, retains the HABS records
and checks the adjacent NEXT and PINS states. The default end is
row 197. For the full command preview use

```sh
python3 -B verification/cloud/hol_knot_pins.py --build /workspace/.proof-native/hol-pins-preview --last 567
```

The [reviewed preview](evidence/hol-pins-handoff-v1/README.md)
compares both recipe paths and validates the reviewed digests.
The following command was used for the completed row 197 replay.
Keep the existing build intact. Use the same interpreter for its
reconstruction. For a new execution choose an unused build path,
create its matching evidence directory and record the tool returns.

```sh
PY=/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12
exec "$PY" -B -u verification/cloud/hol_pins_exit.py verification/cloud/hol_knot_pins.py \
  --build /workspace/.proof-native/hol-rows-167-197-v1 \
  --through110 /workspace/.proof-native/hol-linux-knot-65-110-v9 a3eb0eed1d24e52fc251588e99aacf10ea75001143276c0e506bf526ea64efd9 \
  --through166 /workspace/.proof-native/hol-rows-111-166-v8 8e91b39bb52c303eba1396aed8ce5109a92756a958764db0f1b052b6206dea5d \
  --review-sha256 ace94d03b6b4fd32c3932f9b538289f614dc80abaaa5d2aa64fb4ae89fbe193c \
  --last 197 --execute
```

For reconstruction use the same command without the monitor,
replacing `--execute` with `--check`. Independent review is required
before counting any additional sources.

The [row 198–286 previews](evidence/hol-post-handoff-v1/README.md)
agree on 89 unchanged sources and 83 commands. The [reviewed replay](evidence/hol-rows-198-286-v1/README.md)
passed 321 closed exports, 29 definitions and the unchanged registry
checks. Keep the four reviewed builds and the existing disk reserve.

The [natural operation preview](evidence/hol-nat-ops-preview-v1/README.md)
checks both polymorphic equations at row 287. The [live replay and
independent review](evidence/hol-rows-287-355-v1/README.md) verified
both maps, all 294 closed exports and 26 basic definitions. Retain
the full records and all earlier initializers. The [replay through
row 567](evidence/hol-rows-356-567-v2/README.md) passed all 194
commands, reconstruction and independent review. The complete
archive uses Zstandard. Its 212 additional sources have 810 closed
exports, 107 declarations and one datatype. The [new supervisor](evidence/hol-sha256-v1/README.md)
overlaps input hashing within each sweep. Every command still
runs separately with the same limits. All historical receipt pins
are unchanged.

The [first replay](evidence/hol-rows-568-715-v1/README.md)
passed compilation, linking and inventory but overflowed the stack
while loading Source_fueled_run. Preserve the failed build and
[runner checks](evidence/hol-irun-runner-v1/README.md). Test row 568
in isolation before repeating the full run with the original
statements, declarations and checked source bindings. Keep the
three relation witnesses and count the least relation once in the
full registry. No additional mathematical sources are credited
until replay, reconstruction and independent review all pass.
All five [isolated proofs](evidence/hol-row-568-focus-v1/README.md)
ran successfully with the bounded tactics. The [full retry](evidence/hol-rows-568-715-v2/README.md)
passed row 568 initialization but stopped in row 603. Nine names in
Source_container_generated_history were unbound at definition time.
The failure kept the accepted prefix at 908. Restore the [v1 runtime log](evidence/hol-log-storage-v6/README.md)
before historical inspection of that failure. For v2 use its
[separate log index](evidence/hol-log-storage-v7/README.md).
For either failed build also restore the [prefix request and receipt
files](evidence/hol-irun-json-storage-v1/README.md) before full inspection.
The [decoder preflight](evidence/hol-rows-716-1001-v1/README.md)
requires a fully reviewed predecessor before execution.
The [scheduled replay](evidence/hol-rows-568-715-v3/README.md) passed
reconstruction and independent review, adding 144 sources and 447
closed exports. The [scheduled decoder](evidence/hol-rows-716-1001-v2/README.md)
initialized all 286 modules, then stopped at the first three-coordinate
class predecessor theorem. Restore the [archived request, receipt and
runtime log copies](evidence/hol-decoder-storage-v1/README.md) before
historical inspection of this failed build. The [retry](evidence/hol-rows-716-1001-v3/README.md)
passed reconstruction and independent review, including the generated
type bijections, all 776 export checks and 98 declarations. The [history
replay](evidence/hol-rows-1002-1128-v2/README.md) must include the
four deferred rows 603, 604, 606 and 612
immediately after 1128. Track contiguous and total coverage separately.

The [inductive preview](hol_knot_inductive.py) for rows 568–1350
covers 783 sources, 2,264 exports, 277 direct definitions, 66 recursive
definitions and the split pending datatype. Its [typed audit](hol_knot_inductive_audit.py)
reconstructs the four least relations and the rules, induction and
cases theorems for each. It checks their registry positions and the
distinction between fresh and shared fuel. The 14 witnesses also
include the two datatype theorems. Ten units from row 1275 use
[arithmetic proofs](hol_knot_install_arithmetic.ml).

Run `python3 -B verification/cloud/hol_knot_inductive.py --last 1350`
to preview the full segment. The default stops at row 573. The tests
use source bytes, generated terms and sample traces. ML compilation,
integrated replay and registration review remain open. Both previews
give no additional HOL prefix credit.

The [tail inventory](hol_knot_tail_sources.py) accounts for the last
67 sources. For the live retry chain, start from the reviewed history.
Bind only observed result and review digests, one predecessor at a time.
Keep the older versions in place as pinned controls. Use the repository
root for the new schedules and their matching monitors.

| Range | Prepared successor | Required predecessor |
| --- | --- | --- |
| 1002–1128 and the four deferred rows | [History v3 passed](evidence/hol-rows-1002-1128-v3/README.md) | Decoder v3 |
| 1129–1350 | [Split v3](evidence/hol-rows-1129-1350-v3/README.md) | History v3 |
| 1351–1417 | [Joined tail](evidence/hol-rows-1351-1417-v1/README.md) | Split v3 |

The joined selection uses the original four observers in sequence.
All stages must pass replay and both reviews for any additional credit.
Keep the [standalone split](evidence/hol-rows-1129-1350-v2/README.md),
[Scan](evidence/hol-rows-1351-1363-v2/README.md), [Bytes](evidence/hol-rows-1364-1392-v2/README.md),
[committed trace](evidence/hol-rows-1393-1404-v3/README.md) and
[final callbacks](evidence/hol-rows-1405-1417-v1/README.md) unchanged
as reference controls. Bind the accepted row 1350 digests only in
the joined driver and reviewer for this route.

The [Scan](evidence/hol-rows-1351-1352-focus-v2/README.md),
[projection and prelude](evidence/hol-rows-1367-1368-focus-v1/README.md)
and [committed relation](evidence/hol-rows-1393-focus-v1/README.md)
diagnostics carry zero registry credit. Reproduce the original witnesses,
the relation equivalence and the full declaration checks in the real
registry. The [target preview](hol_knot_final.py)
checks all 77 original quotations and the 67 declaration bindings at
rows 1405–1417. It generates checks for the callback datatype,
both witnesses and the order of all six projections, including
fields of the same type. The [standalone schedule and independent
review](evidence/hol-rows-1405-1417-v1/README.md) agree on all 24
preview fields. Keep both predecessor pins unset until the full
row 1404 result has passed reconstruction and review. The previews
and synthetic tests do not extend the accepted registry.
Run both source previews from this directory with

```sh
python3 -B hol_knot_tail_sources.py
python3 -B hol_knot_final.py
python3 -B -m unittest test_hol_knot_final
```

The [prelude comparison](hol_knot_prelude.py) reconstructs the row
1368 declaration from the upstream NDJSON file. Its 253 lines have
15,447 payload bytes and 253 line feeds. The generated line equation
uses 5,630,365 bytes in the HOL term encoding. The second equation
appends byte 10 to each line. Run `python3 -B hol_knot_prelude.py`
and `python3 -B -m unittest test_hol_knot_prelude`. To check the
actual declarations, include the generated observer, retain both
HBYTES_ records and check both primitive bodies from the adjacent
kernel states. This load has yet to run in the full replay.

The tests use synthetic traces. To use the observer on a replay,
authenticate the prefix through row 1404, compare all previous
observations and both complete states, and retain FINAL_ and HABS_
events in order. The extra relation registry check runs at each
load. No final target is accepted from a preview.

The 1,019-module reset and guard build reached
[843](evidence/agua-checker-reset-guards-v6/README.md),
[880](evidence/agua-checker-reset-guards-v7/README.md),
[887](evidence/agua-checker-reset-guards-v8/README.md),
[898](evidence/agua-checker-reset-guards-v9/README.md),
[964](evidence/agua-checker-reset-guards-v10/README.md) and
[965 modules](evidence/agua-checker-reset-guards-v11/README.md).
After the promotion repairs the [twelfth run](evidence/agua-checker-reset-guards-v12/README.md)
passed the recursive audit. The generated promote_n and pn_arm proofs
assume successful invocation. Reset execution follows from readiness.
Establishing those premises for reachable heaps remains open.
The [worker shutdown audit](evidence/main-stop-cleanup-v9/README.md)
passed on 1,738 modules. It covers no missed sleepers and cleanup.
The 1,743-module extension retains actual acquisition calls and reaches
shutdown on successful quiet and exceptional paths under explicit
premises. The [first reachable failure](evidence/main-stop-reachable-v1/README.md)
compiled from initialization through a report failure while Main runs
before the workers. The [extended build](evidence/main-stop-race-v2/README.md)
compiled three more modules, including a schedule where a worker
holds the idle lock. Two errors blocked five other modules.
The [drain plan](evidence/main-stop-drain-v1/README.md) adds the
worker task table, ordered joins and Main's exit on a first heartbeat
failure. The [selected installer](evidence/main-stop-selected-v1/README.md)
adds a schedule where actor 1 resumes after cleanup and releases its
claim. The [packet extension](evidence/main-stop-selected-v3/README.md)
adds final packet equality. The [worker histories](evidence/main-stop-selected-v4/README.md)
tie both control traces to the original task births and stored replies.
The [general registration draft](evidence/main-stop-registered-v1/README.md)
covers arbitrary handle counts and a mix of returning workers and
workers ready for a final stop read. The
[installer extension](evidence/main-stop-install-drain-v1/README.md)
joins the shutdown history to controlled installations that return
no retained key, then waits on stored handles. Use all 1,789 modules
together. The [first build](evidence/main-stop-install-drain-v1/diagnostics.json)
verified 1,739 reused compiles and added 15 before the next module
reached the 12 GiB RSS limit. The [retry](evidence/main-stop-install-drain-v2/README.md)
expands 274 aliases in pending files. The [recovery trial](evidence/main-stop-install-drain-v1/restore-trial.log)
located the inputs for 1,762 distinct compiles in two origins.
Use the [extended selection](evidence/main-stop-early-drain-v1/README.md)
to compile those changes with a mark-free gate-zero schedule.
One worker claims key zero before all other tasks are created.
After Main's first report fails, cleanup wins the resolver race.
General progress, native identity,
completion of the build and recursive checking remain open.
Continue the shutdown, reachable heap and byte-backed reader proofs. Use one proof job
at a time. The [workflow review](WORKFLOW_REVIEW.md)
explains which historical checks apply to the old recovery route. The Linux
incremental runner verifies original compiler receipts and dependency objects
before reuse and requires a new full kernel audit for a checked result.

## Earlier recovery work

The records below describe the paused recovery route at their original scope.
Its operational prerequisites apply only if that route is resumed; they do not
override the independent fresh-build decision above.

The coherent recovery sources and closure audit are pushed at `c971ec66`.
Root has now issued canonical combined peer `84dd7a0a` (900 pins / 138,114 bytes)
and root `016f45ba` (901 pins / 133,101 bytes), actual `995d40`, exit 0.
Generation `a88af820` retains the exact issuance; independent review `dd1faa1c`
passed 403 checks of canonical bytes, closed schemas, maps, receipt joins and
source-review chronology. The earlier source inventory authenticated all 694
current source pairs; neither this finite review nor root issuance repeats that
900-file scan or establishes current physical capture/absence authority.

Root API clearance `f35b6f35` then rederived MAT9 from ten actual metadata
buffers / 1,330,052 bytes. The selected builder had independent 45-check /
168-rejection source review. Actual placement `692c56`, exit 0, wrote exactly
62,250 source bytes, SHA `3f5ca42a` (generation `5c459d66`). Only the six
helper/plan/outer/guard/source-root/source-peer descriptors changed; every other
MAT8 source byte remains unchanged. MAT9 has not been executed. Concrete peer
`2a13f37f` passed 54 checks; map peer `4b764253` passed 21 checks, and the held
peer record passed 69 checks / 17 negative cases (`6dc290f3`). Root independently
authenticated 35 source/metadata files / 7,532,255 bytes (`79fa73`), including
all 28 direct source leaves and the retained old review-map membership.

Canonical MAT9 peer `87f814af` (28 pins / 8,728 bytes) and root `ad3dc387`
(29 pins / 7,643 bytes) are now issued by root (`d5e000`, exit 0). Generation
`9c57028a` and the complete tool return preserve this source-only issuance;
53 source/metadata files / 7,676,463 bytes were authenticated. The new direct
maps do not replace the complete old 28/30 review maps or nested combined901
and historical obligations. Finite independent actual-issuance review `e3ecadbb` passed 84 checks and
43 negative cases;
no current selection, capture, final U/K/R fit or runtime admission is claimed.

The four earlier helper/plan/outer/guard files total 751,528 bytes (`26ae4b`;
independent concrete review `9ced6f60`, 45 checks). Their plan retains all 892 old
explicit inputs and adds the repaired helper. The conserved-reader map audit
`6766757f` preserves separate original 583, base/recipe, post/capture/history
obligations. Five new repair-review artifacts remain offline provenance.
The next selection must retain all 15,721 old pairs and has not been generated.
Its known source subtotal is 1,880,261,633 bytes, including the four files, actual
combined review bytes, MAT9 and its two actual reviews, before selection/other
controls. This is not a final U/K/R bound or admission. No capture or proof has
run with these sources; final fit and execution admission remain open.
Proof endpoints are unchanged and `full_port_complete=false`.

The retry failure metadata is now validated: root disposition `0956aba6`
was produced by validator session 40853 (start `a847cf`, terminal `fe4aa5`, exit 0).
The bounded check authenticated 34 metadata files / 41,697,320 bytes, every
first-pass row and the exact original/fresh-wrapper joins. Independent review
`22675e0a` passed 75 receipt/disposition checks; it did not repeat the 34-leaf
journal validation. Failed capture 85836 remains exit 1 with 15,721 inputs /
1,879,160,269 bytes captured and zero second/final passes. This accepts failure
evidence only. No successful preparation, current physical identity, absence,
gate, compiler or kernel acceptance is established. `full_port_complete=false`.

The held history-validation repair `ce4f8d19` now has independent review
`e734e294` and root source clearance `90fabf58` (32 authenticated metadata pins).
It changes only `V13_G7_ANCHORS['source_root']` to the existing `root_source`
key at line 2196; the validation tag and every other source byte are unchanged.
The bounded regression checks both complete-map handoffs; it does not execute
the provider or establish preparation success. Canonical files remain unchanged.
A coherent new helper/plan/outer/guard/MAT dependency generation and fresh
capture controls are required before another capture. `full_port_complete=false`.

2026-12-14 actual retry capture: session 85836 exited 1 (`6441dd`, `29201f`,
`f02e9f`) after reading all 15,721 inputs / 1,879,160,269 bytes. History validation
failed at `recovery_operational_v13.py:2196` with `KeyError: 'source_root'`.
No second pass or final identity checks ran; no history/preparation output,
fresh absence scan, gate, compiler or kernel acceptance was produced. The exact
original full11 collection is `e05b8675`, outcome `d4fb6317`. Preservation
inventory `0b1641fe` rehashes 20 files / 38,199,290 bytes and confirms stdout equals
the saved outcome. The original whole-second clock wrappers remain unchanged.
Reviewed adapter `689a59a9` (root `97511577`) ran successfully (`232f6f`, exit0)
and constructed fresh wrappers `37231ef9`, with provenance `efcdabe5`. Their
UTCs record this new construction, not the original call-return instants; every
original tool argument/result/session/order is conserved. Root failure metadata verification and independent finite receipt review
now pass, as recorded above. This is preserved failure evidence, not
preparation acceptance. The 13 ordinary jobs remain unchanged.

Issuer source root `20d0a340` and initial-stage admission `14065fb0` preceded the
actual capture. Request `deb5e4bc` passed unchanged 11 GiB headroom / 4 GiB disk
floors. Its fresh observation recorded 34,743,250,944 B host available RAM,
34,359,738,368 B cgroup limit, 30,227,312,640 B cgroup headroom and 24,469,131,264 B
free disk. Admission covered only initial SC+H; final U/K/R admission remains
open. All proof endpoints are unchanged and `full_port_complete=false`.

Historical source checkpoint before this retry:

The concrete retry capture packet now has independent clearance `71263820`
(401 rederivation checks plus 151 static checks) and root clearance `be96850c`.
Its runtime source map remains exactly ten pins; separate binding/history and
later U obligations are retained. Issuer review, initial admission and actual
retry capture are still pending. No compiler/kernel endpoint changed.

Latest retry checkpoint (2026-12-14), `ae05e154`: actual source/stat observation
`141fc8` passed with 15,721 inputs / 1,879,160,269 bytes. Root `cd947d91` and the
independent metadata review retain all 15,714 prior pairs and exactly seven new
files / 48,800 bytes, including the missing freeze. Binding `77419c40` and history
companion `856f935f` were generated by root (`42dab4`, exit0); their exact bytes
passed 129 independent checks. The ordinary 13-job history remains unchanged.
Root generated six held capture files (`55b2f3`, exit0), totaling 47,757 bytes;
capture source is `78f0b3b4` in preparation-source-v10, for fresh attempt-v11.
No retry capture has run. Advisory width observation `7a74f5` gives conditional
five-file metadata size 54,458,086 bytes. Corrected conditional H/Q forecasts are
142,293 / 3,244,813 bytes; issuer verification and initial-stage admission remain
pending. Root checkpoint rehashed 322 source/metadata files / 33,806,941 bytes.
Final U/K/R admission, actual preparation, fresh absence, gate, compiler and
kernel work remain open. `full_port_complete=false`.

Latest source checkpoint (2026-12-14): retry static checkpoint `daad0f69`
preserves 123 source/metadata files (21,082,893 bytes). The exact three new
planner/configuration/proposal files were placed by root (`307902`, exit0),
independently reviewed (`29c5589c`) and root-cleared (`bbdcf3ca`). Their review
maps each contain exactly those three files; offline audit metadata is separately
bound. New role contract `26835a71` retains the original caps and distinguishes
initial capture admission from later U/K/R admission. The reviewed recipe retains
all 15,714 failed-capture inputs and adds the missing 937-byte freeze. The actual
new selection/count/bytes, driver, binding and capture remain pending. Supplemental
finite source audit `1e7b57b9` checks 3,827 distinct physical references, all already
selected; it does not prove exhaustive dynamic closure. The failed capture and
13-job proof/audit/archive history remain unchanged. No new proof endpoint;
`full_port_complete=false`.

The user requested moving this ongoing work to Codex Cloud, with the same goal:
complete a faithful end-to-end port of the pinned con-leche and con-agua in Rocq
and HOL Light, including the actual upstream x64 execution chain. The user
authorized managing subagents and wants sustained progress without shortcuts.
Keep `full_port_complete=false` until every fidelity obligation and final kernel
audit is closed. A cloud setup, source review, compilation, module count, or
successful configured replay is not end-to-end completion.

## Current Cloud checkpoint (2026-12-11)

The actual V7 Rocq replay, session48634, finished exit1 at module693,
`AguaLArenaNameStringPromotionPreparation`. It reached692 markers:577 original
partial-certificate reuses and115 fresh compiles. PoolCopy0 source809b and its
Facts/StringQuery dependents compiled. The next compiler reported an unbalanced
intro pattern at line121, characters99-100. Receipt2d85ff82 records0.64289233s,
455593984B peak sampled group RSS and27858124800B minimum headroom. This was a
syntax failure within the unchanged limits. There are118 receipts (117 success,
one failure); no whole-target recursive kernel audit or new endpoint acceptance.
`full_port_complete=false`.

The exact five-return full11 terminal is retained at
`evidence/persistent-string-promotion-gate-materialization-root-launch-v8/guard-tool-terminal-collection.json`
(SHA643ff19e). Independent failure reviewf7f0fe04 and root metadata disposition
e7b5515c agree on the boundary. Root adopted147 peer copies after byte comparison
and retained the failed source separately. Whole failed V7 preservation is now
accepted by root792d7bbc and peera9b6f0d2. Archive job87576 finished exit0 in
12.691s; archive5e44d5f4 contains13392 members/49276239 compressed bytes. The
reviewed worker checked complete member contents/metadata, gzip CRC/EOF, tar
padding and unchanged before/after/final inventories. Root and the independently
authored reviewer separately rehashed the complete compressed file. The failed
generation itself contains12441 files/721 directories/97433822 file bytes.
No failed objects are accepted reuse origins. The exact three-return full11
archive terminal is evidence/persistent-string-promotion-generation7-preservation-actual-v1/tool-terminal-collection.json
(SHA9f70f030); all actual returns are preserved unchanged.

All preceding launch steps passed: independent boundary56240 (13576 inputs,
1997588551B per pass, rootc016ea1f), writer34705 (13577 inputs,2000152517B per
pass), and post18108 (rootc2ba4594). The exact gateb3378934 was dispatched and
must not be reused. DriverV6 root19c052d5 covers all15 implementation pins and
251 context pins; the actual old record rejects and the exact new record passes
the unchanged source_clearance predicate. Companions root7d2072ab preserve proof
and payload limits; only the exact current physical journal allows128MiB.
That106489530B journal is retained losslessly as4903614B gzip4f606629, with full
readback verified against72e602e6. After cloning, run
`python3 verification/cloud/evidence/persistent-string-promotion-final-boundary-v8-report-portable-v1/restore.py`
before reviewing its raw-file references. This preserves metadata only.

Source-only candidatece2fa82a adds one missing closing bracket at byte6334,
line121; every other byte, statement, definition and import remains unchanged.
Independent51-check reviewcfa62f8b and root81d3d0c9 clear this exact source delta.
The fix is now promoted under the shared lock by root72613bec, actualb3827fexit0.
Canonical source isce2fa82a; retained before-source and failed native source stay
a7debe5c. All694 current source files/3010307B were physically rehashed against
the V8 pins. The fix remains uncompiled; no694 endpoint or kernel acceptance.
V8 source peer83af3b46 passed218 checks:694 modules/6675 import edges/eight
targets,577 original583-certificate reuses and117 fresh compiles, unchanged
resource limits and no failed/diagnostic origins. The source packet is frozen;
new V13 launch/history admission is pending. Proof48634 and preservation87576
bring the required history to13 jobs/704 leaders/68 controls, retaining the
original null-session job. This is recorded history, not a fresh absence scan.

The completed13-job prefix is independently reviewed (9b1a2ed6) and frozen
(ca3a3e78 history;4bd2207b vectors). Fresh V8 execution still requires complete
admission under the unchanged caps:16,384 paths/2GiB aggregate/256MiB per leaf.
The prior full union exceeded those limits. A historical-evidence provider is
now implemented and independently source-reviewed: providerb55630fa/policyde41922a
passed123 peer checks, and helpere9c73419 passed32 concrete/49 fictional checks.
It preserves seven exact G7 map scopes, two explicit HOL map authorities and
the unchanged fixed historical post replay; current694/original583 reads remain
physical. Source clearance does not claim an actual archive decode or proof.

Root component checkpointa9bea4a6 rehashed268 source/metadata files/41286645B,
including137 historical authoring files. Targeted compact metadata serialization
passed566 independent checks/92 fictional fixtures; it changes only seven selected
save calls. Phase analysis retains a15311-file/1857824235B proposed base and an
89791485B nominal allowance before all final additions and external buffer copies.
The complete physical closure, all temporary allocations and integrated downstream
sources remain pending. No caps were raised; hard Python heap/RSS bounds and actual
physical feasibility are not claimed. Combined V13/MAT8 source review is now
complete: peer6ab1a790 and root19a88b4d bind all694 current sources. Final MAT8
5e57cfd0 changes only the two review hashes from draftd669d66b; independent64-check
review675f88b5 and rootaba1a930 verify every other byte/AST definition unchanged.
The summary validator016d30d8 passed246 independent checks and rootf7fb73d7;
it validates exact logical witnesses and each authenticated per-path census.
Root checkpointc2abc7cc preserves these sources and1324 source/metadata pins,
including three exact external generated Rocq source dependencies. A stat-only
known source union is15570 paths/1875072260B; final downstream controls, generated
history and capture metadata remain uncounted, so this is not admission. The
preparation/boundary/writer adapters and complete phase budget remain pending.
The goal remains active; no new compiler or kernel acceptance.

The held V13 adapters now have independent and root source clearance:
collectorV7 (24 independent checks), the three-role preparation/boundary/writer
transformer (180), selection planner03 (212), and metadata preparation/writer-post
transformers (536). Root checkpoint16af953f rehashed258 source/metadata files,
10663473 bytes, preserving failed drafts and actual tool returns. These are
held source transforms: no concrete initial selection, provider execution,
preparation, fresh absence scan, gate or compiler run is accepted. The acyclic
role contract keeps concrete capture source out of its own initial input map;
explicit later control additions and all retained-read/serializer allocations
must be counted. Root authored the planner; its independent implementation
review is separate. The root metadata review's mistyped hash and failed check
remain preserved; the corrected check passed. Complete stage-budget admission
and the final control adapters remain pending; full_port_complete=false.

The initial V13 source selection is now concretely derived and stat-counted.
Reviewed driverf6db91a2 passed78 author and444 independent checks; rootc14fdee1
clears58 source/metadata pins. Actual source/stat call56e647 finished exit0:
15714 paths/1879111469B, largest leaf145236068B, sorted first-pass raw upper
envelope1879878851B. It read fixed source metadata and lstat metadata only;
selected nonmetadata payload hashes and identities remain unchecked. Root66f06d30
independently re-derived the exact planner declaration and checked the actual
output/return joins over45 metadata pins. Necessary provider margin is68504251B
before generated history and later controls; this is not complete admission.
The three held request-control transforms now have230 author/358 independent
checks and rootfe225fd0, including explicit root-issuer rejection when omitted.
Checkpoint0a08506a preserves175 source/metadata files/20525946B and the source
phase ledger. Concrete binding/history, capsule controls, complete laterU/K/R
selection and real phase allocation admission remain pending. Conditional
serializer scenarios are source forecasts, not observed capture outputs or
proof of fit/failure. No new provider, capture, absence scan, gate, compiler or
kernel run is accepted; full_port_complete=false.


The V13 binding and six concrete capture source/template files are now generated
and reviewed, with no operational request or capture. Binding source02 passed485
independent checks; the actual binding/history companion reproduced exactly in129
checks. The original13 jobs/704 leaders/68 controls and verified three-part HOL
representation remain unchanged. The six capture files reproduced exactly in321
independent checks and root1cc6fd; concrete root review5d7683c6 covers their ten
runtime source dependencies. The binding and history companion remain separate
mandatory later U inputs; offline source-generation provenance remains preserved.
Capsule adapter05 passed443 independent checks plus15 late-resolution checks,
preserving two fixed template pins and nine late NULLs without a self-hash cycle.

Advisory stat observation measured15714 leaf and1554 ancestor width vectors.
The five distinct compact capture metadata files have a54428540-byte successful
shape for those widths. Independently checked source projections add142293 bytes
of generated history and3243304 bytes of preparation result. After the3124899-byte
binding, the necessary provider allowance is7565215 bytes before all other U
controls and K/R. This is conditional size accounting, not runtime admission or
a hard Python heap/RSS bound. Current payload hashes and future identities are
not accepted. All remaining controls, full closure and external buffer lifetimes
still require final admission under unchanged limits.

Root checkpointfd98ddfd rehashed343 source/metadata files totaling25698449 bytes,
preserving failed drafts and the root tool-envelope read failure before its
successful correction. Concrete capture request issuer, boundary/writer controls,
actual capture/acceptance, fresh absence scan and the new proof replay remain
pending. No new compiler/kernel endpoint is accepted; full_port_complete=false.

The concrete capture issuer90a6 and confirmer7bd9 are placed in the new
root-launch-v10 directory as two source files only. Root source reviewc4d8e53d
rehashed35 source/metadata pins and independently reproduced all six literal
issuer retargets;162 independent checks passed. The resource gate, late root
review hash argument and all remaining source bytes are unchanged. Every actual
poll and auxiliary file must later remain within the32-child directory limit.
No request or capture was issued. Separate initial SC+H phase admission remains
under review; later U/K/R and all proof gates remain closed.


A pure preparation-reuse fragment now passes13 author and14 independent
checks (source6645730c, root0363f08e, peerb6ca2c79). It retains the exact prepared
tuple and original byte-object references so the future writer can use one
shared provider owner. The first version's identity gap and correction are
preserved. MAT/provider/writer integration and final input/phase admission are
still pending. Fresh boundary output will use boundary-bindings-v10; v8/v9
already hold historical evidence and must not be overwritten.

The next HOL execution source chain is now independently reviewed: metadata
readerV2 bf6ce200/helper227d4633, context binderV3 683c90c0 and generation
clockV3 34d278ee. Reader49 author/18 peer, binder18 author/27 peer and clock4
successor/3 peer source checks passed. Root source checkpointd80d01ee rehashed
106 packet files and13 existing dependencies, with no native payload reads.
The full39-job execution, actual initial context/native origins, runtime capture
and final audits remain unperformed. This adds no accepted HOL endpoint.

The later full39 integration sources are also reviewed: clockV4 e6090cfa
adds all228 raw receipt/evidence copies before observer39, and pure instantiatorV2
70ba444b constructs the held source/context/plan chain. Clock21 author/25 peer
and instantiator51 author/17 peer checks passed. Root checkpoint79ecf06d
rehashes48 new packet files and49 existing dependencies. Actual public request,
current native closure, staging and all39 jobs remain unperformed; the runtime
adapter stays closed. No additional HOL proof is accepted.

Root terminal-only checker output8a3058e8 was written during a brief executor
transport disconnect. Its tool terminal was not observed and is not invented.
Readback7f4a85 rehashed all839 declared files after reconnect without rerunning
the checker. The proof48634 terminal itself was fully retained before disconnect.
The richer root metadata reviewe7b5515c separately completed with actual069f42exit0.

Continue this checkout and `complete-upstream-port`; do not reset to the original
starting commit. Exact Linux toolchains are installed/tested and reusable
install/start configuration is saved as draft5, unpublished. The user authorizes
periodic coherent commits and pushes without force-pushing. Root owns Git and all
actual proof/audit/archive/capture/scan jobs; one actual job at a time. Pause other
agents' commands/writes during captures and scans. Never overwrite frozen evidence.

The last source mutation promoted Pool809b after isolated46293 passed2.693s;
its first/second Qeds completed0.011s/0.007s, both exports closed. Root184ca4ed
verified all694 current sources. Historical failed V6/70628 and diagnostic42707
remain preserved. V6 archive4ff6cd1d/root03328d58 is accepted for preservation
only. The new V7 failure does not invalidate that evidence or accept a694 endpoint.
The899 packet remains inert until a successful694 endpoint and independent audit;
its577 reusable origins remain the original583 certificate, never failed V7.

Broader accepted scope is unchanged: fresh Linux HOL342 mathematical files with
516 closed exports; historical HOL446 distinct. Main Rocq4440 cumulative targets,
3299 last full recursive audit; con-agua5684 cumulative targets,2181 last generic
x64 recursive audit. Actual-x64 history covers8 kernels/22 bounded properties,
not the full compiler/loader/ISA/hardware-checker chain. Definition correspondences,
remaining HOL stages, native refinement and final recursive audits remain open.
Counts are not overall completion percentages. Consult CLOUD_HANDOFF.json,
STATUS.md, RESULTS.json, PROGRESS.md and the named immutable evidence.

## Latest actual capture: 2026-12-14

The actual initial V13 preparation capture ran on2026-12-14 as session47763
and finished exit1. It completed the first15714-file/1879111469-byte full hash
pass, then MAT.prepare refused a required input absent from its selected map:
name-string-preparation-v7-syntax-candidate-v1/freeze.json, SHA f8f4e89b,
937 bytes. The file exists with the expected hash; this is a selection omission.
No second pass or final identity checks ran; no history or preparation result
was written. No compiler or kernel job ran. The original failed capture/request/source
records remain immutable; do not rerun or overwrite generationv10.

The exact two-return full11 collection7ab74629 retains start6ec702 and terminal
254d17. Independently source-reviewed failure validator4c449c03 ran as48934,
exit0 (b329f3/77e928), checking25 fixed metadata files, every first-pass row,
request/resources/quiescence, the exact traceback and four absent output paths.
Root failure disposition8ee3db16 accepts failure evidence only; it accepts no
whole physical snapshot or full preparation. Provider/initial phase admission
was separate from later U/K/R: unchanged initial provider accounting2079121690B
left68361958B. The reviewed ledger separately charges streaming two-block
transitions, row serialization and context references, and claims no hard Python
heap/RSS bound or continuous capture watchdog.

Four scoped static scans found2988 exact selections among2989 required refs,
with only the937-byte freeze missing and no conflicts. This is not an exhaustive
proof of all dynamic legacy/provider readers. The reviewed retry path plan
preserves every15714 old input, adds the required freeze and all new static
control obligations, and requires a new census. Keep unused boundary-bindings-v10
so MAT8 and collector7 remain unchanged; use fresh selectionD11, capturev11,
sourcev10, root-reviewv10, launchv11, requestv11 and acceptance-contractv11.
The absent actual-acceptance-v8 path and other downstream paths can remain.
No retry source generation or runtime admission has occurred.

Staged writer/boundary wrapper02 passed1319 independent checks/40 rejection
cases, preserving251 ancestral controls and original required pins. It remains
uninstantiated. Pure future-success metadata verifier02 passed599 author/653
independent checks; its draft01 metadata-shadowing bug is preserved and repaired.
That verifier was not invoked on this failure and still needs its filesystem
reader. Root checkpoint9ca2ce28 rehashed390 metadata/source files,80266710 bytes,
covering actual failure evidence and separately scoped source progress. The13-job
ordinary proof/audit/archive history is unchanged. Current promotion replay
remains692/694, syntax fix ce2fa82a uncompiled; all broader correspondence and
final audits remain open. full_port_complete=false; the goal remains active.

## Checkout and first actions

Repository: https://github.com/FawadHa1der/conleche-to-hol-rocq

Branch: `complete-upstream-port`. Start at the exact commit supplied by the task
submission. Read `verification/CLOUD_HANDOFF.json`, `verification/STATUS.md`,
`verification/RESULTS.json`, and `UPSTREAM.lock.json`. The lock's `port.commit`
identifies the original audited revision, not the continuation branch HEAD.

Use a fresh parent workspace with this repository and the two upstream siblings:

```sh
python3 verification/cloud/workspace.py --clone-upstreams
```

That helper inspects tools and clones exact pins; it does not install a toolchain
or execute proofs. It refuses to overwrite an existing mismatched upstream.
Preserve standalone con-leche versus the different con-agua vendored revision.

Measure `/proc/meminfo`, the process's actual cgroup memory limit/current usage,
CPU and disk before expensive work. Host MemTotal can overstate container RAM.
For large joint Linux Rocq checks, the [staging forecast](evidence/rocq-admission-forecast-v1/README.md)
reports observed memory costs between preflight and kernel admission.
Run `python3 -B verification/cloud/rocq_admission_forecast.py --profile agua-effects`
before staging. This is an advisory estimate. The runner checks live limits.
64 GiB was the local sizing recommendation, not a verified cloud requirement or
available allocation. The largest recorded compiler peak is about 11.9 GiB;
the full replay peak is unknown. Report an actual capacity blocker if present.
Do not provision a paid external VM without a provider/budget authorization.

## Rebuild the proof environment

Recorded working versions are OCaml 5.4.1, Rocq core/runtime/stdlib 9.2.0,
Camlp5 8.05.03, Zarith 1.14 and camlp-streams 5.0.1. Inspect
`verification/logs/rocq-native-toolchain-checkpoint.json` for exact source hashes
and `audit/evidence/toolchain.txt` for the earlier Linux package environment.
Inspect the HOL bootstrap source/hash records before selecting HOL Light; the
historical Linux package was `1:3.1.0+git20260619-2+b3`. Do not substitute current
HEAD or a different proof kernel silently. Bootstrap serially with recorded
versions, verifying source downloads and reporting dependency availability.

The local `.proof-native` directory, opam prefix, Mach-O executables, stopped
Docker container and 18 live native HOL parents are absent from Git and cannot
be assumed available in Cloud. Archived `.vo/.cmi/.cmo` files and receipts are
historical evidence. Fresh Linux builds and HOL replay are required unless
exact source/object/toolchain compatibility is independently demonstrated.

Historical helpers contain absolute Mac paths, Darwin `vm_stat`, process-start
identity checks and `F_NOCACHE`. Preserve them and their immutable manifests.
Create new, reviewed Linux drivers using portable paths and cgroup-aware memory
accounting. Do not rewrite historical hashes, fabricate receipts, or weaken
proof acceptance. Launch one real compiler/kernel/HOL job at a time, preserve
every failure and admission refusal, and monitor/stop only the job's own group.
Read the frozen memory review in
`verification/logs/proof-memory-admission-metric-review-20261203.json` before
changing resource policy; it does not authorize lowering proof requirements.

## Current accepted boundaries

- Main Rocq: 4,440 cumulative target-checked modules; last full recursive audit
  covered 3,299. See the Main checkpoint named in `CLOUD_HANDOFF.json`.
- Con-agua source: 5,684 cumulative target-checked pairs, through exact typed
  string lookup. Authoritative checkpoint:
  `verification/x64/checker-typed-name-string-projection-checkpoint.json`,
  SHA256 `29e092855e613083e25bba4efc3be18712504b3565cddda538dd30a835b925b5`.
  Last generic x64 recursive audit covered 2,181. Counts are not percentages.
- HOL: actual local accepted registry 446, with stage1's ten exact closed
  `Source_success_refinement` exports audited. Cloud must reconstruct its runtime.
  Stage2's prospective registry 481 has **not** been proved or accepted.

## Immediate pending work

1. Four string push modules: `InternModel` and `InternPush` compiled successfully.
   `InternSlices` failed on the ambiguous `[->|->]` token pattern; the current
   proof-only spacing repair `[-> | ->]` has not compiled. Its second source
   snapshot exists, but admission refused before a second compiler attempt.
   `InternPushWF` is unattempted. Preserve all four actual attempts and five
   admission observations in
   `verification/logs/x64-typed-name-string-push-cloud-freeze-v1/`.
   Port the reviewed v2 firstcheck recipe, compile, then independently kernel
   check before advancing the accepted boundary.
2. Three string writer modules have a reviewed ready Mac recipe, independent
   of the pending push/intern modules, and remain uncompiled. Five full
   `intern_nstr` modules and four actual caller companions are source-reviewed,
   uncompiled, and need their real prerequisite acceptance materialized. Their
   draft recipes intentionally fail closed. Do not invent a future baseline.
3. Two promotion transport modules are source-reviewed and uncompiled.
   `pool_copy0` requires `Grow0/SlKeep`, not global prefix agreement;
   `copy0Loop` is an embedded statement. `pi_nstr` clears CTL[1] while scratch
   rows remain. Use a separately named transient invariant and prove actual
   promote/dropScratch restoration of full NWF; do not weaken full NWF or
   replace execution by a structural premise. Scratch-hit handling differs
   in `internPersistent`.
4. HOL stage2: 33 prerequisite modules and two controllers passed compilation
   and artifact reviews. The v4 proof recipe passed independent/root review
   and 28 synthetic regressions, but **no actual proof request ran**. Two
   memory deferrals are preserved; sample002 reached the runner and refused
   before request/session creation. Rebuild Linux runtime, then audit all 146
   exact exports, hypotheses, free variables, axioms, definitions, rewrites,
   registration witnesses and actual runtime dependencies. The generated
   definition delta is unknown; do not assume it equals the direct source
   definition count. Main record:
   `verification/logs/hol-native-dynamic-restore-stage2-proof-proposal-v4.json`.
5. HOL stage3 is a 32-source/129-export metadata plan conditional on stage2.
   Four original interface files were missing locally; recovery metadata exists
   but no Docker copy ran. Cloud cannot access that local stopped container.
   Reconstruct exact interfaces or produce a reviewed fresh build and receipts.

## Keep the whole goal

Continue the parser and record/error correspondence, actual checker/declaration
semantics, replacement primitive foundations, inductive model and recursor
construction, installed quotient/Nat behavior, Main worker/installation/fairness
and runtime identity, HOL dynamic recursive promises and GraphRecKit, con-agua
reachable-state invariants and allocating guard/install/fold composition,
sufficient fuel/termination, and actual compiler/ABI/instruction encoding/ISA
execution refinement for the pinned upstream artifact. Finish both systems'
definition-level correspondence and final recursive kernel audits.

Use the detailed obligation records in STATUS/RESULTS, not this short handoff as
an exhaustive proof specification. Keep explicit primitive premises and existing
axiom boundaries; no admissions, fake kernels, weakened statements, assumed
endpoint equivalences or completion based on differential fixtures alone.
`verify_all.sh --proofs-only` replays configured checks; it is not the full-port
completion test. Preserve the failing full-completion gate until justified.

Commit coherent, audited progress on the continuation branch and record actual
commands/results. If cloud limits prevent a particular replay, keep working on
independent obligations, preserve the exact blocker, and report it honestly.
