# First ROM call and stored rule production

This source plan extends the [verified compiler selection](../agua-worker-pins-build-v3/README.md).
It preserves the earlier 59 ordered targets, their 6,688 modules and
all direct imports. Six new roots add 15 modules. The [comparison](comparison.json)
matched an independent full traversal of 6,703 sources and 95,880
imports. The replan took 1.404 seconds and the full traversal took
9.384 seconds. The larger kernel projection preserves all 174
previous targets and adds six more. Recursive checking is pending.

## Partial compilation

The [driver](driver-exit.json) exited 1 with a single timeout after
300.212 seconds. The last logged tactic in `AguaLPendingRuleSum.go`
was `assumption.` immediately before `Qed.` There is no completed
timing for that command. `AguaLPendingRuleStored` was blocked.
The [verified archive](verify.json) preserves the interrupted command.
The [new objects](new-compiler-outputs.tar.gz) preserve all thirteen
new successful outputs. [Origin checks](check-origins.log) verified
6,701 successful compiles including all 6,688 inherited entries.

Run [partial_reports.py](partial_reports.py) on the retained result
for the [18 closed commands](partial.json) covering 1,693 distinct
names. These include the 73 new x64 queries verified against the
separate manifest and the inherited 15 reports with unchanged
source, receipt and log hashes. No credit is taken here for the
remaining two groups or the pending recursive audit.

## Proof scope

The [worker draft](../../../../rocq/AguaLPendingRuleStored.v) follows
both branches of tgt_stored_rules. The proposed push theorem derives
Pushed from a reached call site, its evaluated arguments and a successful
invocation of cons_block_recs_push. Live and Published are needed to
propagate those properties from the incoming bank. Other publishers,
promotion and preservation through handoff remain separate obligations.

The [numeric draft](../../../../rocq/X64DriverNumericPresize.v) follows
presize_tables for 89 to 185 steps and both calls to the first ROM
traversal. The endpoint lies between 375,428 and 375,524 steps for
matching pins unless the target intervenes earlier. It retains the
four original premises and the same remaining stream of choices.
The [source check](source-check.log) compared 895 pinned bytes,
203 instruction positions and 28 signed branch or call targets. The
three transfer families use the direct equality proof from the
[pin diagnostic](../x64-pin-transfer-focus-v2/README.md). Matching
the first reader prefix through the anonymous miss is still open.

## Reproduction

Use the pinned Python with `-B` from the checkout root. Run
[source_check.py](source_check.py) and [compare.py](compare.py)
in this directory, followed by [test_presize_reports.py](test_presize_reports.py)
with `-v`. The [five tests](report-tests.log) cover all four
provenance fields of the inherited 15 reports. The [preview](reports-preview.json)
adds 37 worker and 73 numeric queries. Run [presize_reports.py](presize_reports.py)
with `--preview` for the source roster. Use `--finish BUILD`
after the compiler and origin checks on a successful selection.
The expected total is 1,715 distinct names in 338 files across 20 commands.

`proof_acceptance=false`, `full_port_complete=false`.
