# Recursive check of linked input, worker and x64 paths

[The launch](launch-tool-return.json) selects 48 targets, 5,535 modules
and 70,743 direct imports. [The plan](delta.json) uses the
[request base](../agua-elf-request-rows-v1/plan.json). The
[receipt forecast](forecast.json) checked 66,196 files, finding 5,511
reuses from the [linked frontend](../agua-elf-linked-queue-v3/README.md)
and 24 additional entries from the [guards and mapping selection](../agua-guards-and-map-v4/README.md).
The [request check](inspect-start.log) matched all 11,077 inputs.
The terminal review follows below.

The dedicated `agua-linked` profile binds the complete target order and
the hash of every source digest and direct import list. It preserves
the 1,333-module checker and 2,062-module return selections. Other
profiles and the pinned Linux runner are unchanged. [136 tests](profile-tests.log)
cover the driver, forecast and evidence tools.

The [preflight](preflight.json) measured 24,747,565,056 bytes of effective
headroom. The objects total 254,932,311 bytes. The earlier return
check peaked at 8.19 GiB for about 168 MB of objects. Proportional
scaling suggested about 12.4 GiB. That estimate is uncertain. The
new checker profile allows 14 GiB and 21,600 seconds, with the same
7 GiB live reserve, 0.1-second monitoring and full assumption checks.
The frozen memory review and earlier historical limits remain unchanged.

This selection connects the prepared entry and print arguments to
source rows and a typed queue. The mapping paths retain foreign service
frames and the worker reduction still has semantic obligations.

## Passed recursive audit

The [kernel receipt](kernel-receipt.json) records exit zero on
16 December at 10:01:57 UTC after 6,825.50 seconds. All four
categories in the [assumption report](kernel-summary.txt) are empty.
[Independent inspection](inspect-finish.log) checked the request and
receipt, all 11,077 inputs and one visit to every selected library.
[Compiler review](check-origins.log) checked 66,200 files, accounting
for all 5,535 original compiles. The [terminal record](terminal-tool-return.json)
matches the [launch](launch-tool-return.json).

The 65,217 samples show peak RSS of 8,161,046,528 bytes. Minimum
headroom was 14,451,834,880 bytes. The [terminal digests](inspect-kernel.log)
bind the kernel receipt and log. All [five snapshots](inspect-prefixes.log)
match the final evidence. The [archive](build.tar.gz) retains the result,
sources, markers, plans, driver snapshots, commands and complete logs.
It excludes the compiler objects already preserved at their origins.
Check [the archive hash](build.tar.gz.sha256) from the repository root.

The request preserves all 5,511 linked queue modules plus 24 from the
guard and mmap selection. It also preserves the full return-trace audit
and the earlier interrupted 1,333-module checker selection. Their
original evidence and statuses remain separate. The checked theorems
retain hypotheses about the running checker, service frames, input
and source semantics. The later ordered worker and buffered read
drafts fall outside this request. `full_port_complete=false`.

## Recovering the compiler inputs

On a clean machine with the pinned Linux tools and sources, try
`python3 -B verification/cloud/restore_rocq_origins.py agua --audit`.
It includes the linked queue, the earlier worker inputs and four later
builds using one shared base decode. The two partial builds contribute
only their successful compiler outputs. This option checks the exact
combined plan. The smaller `--linked` option remains independent.

[97 tests including shared file trials](restore-sharing-tests.log)
cover exact source, output and receipt comparisons, corrupt retries,
failed links and independent publication. In private trials the recovery
tool links omitted source and object files from matching staged paths
and verifies each new path by SHA-256. On filesystems without hard links
it copies the data. Published restorations always use independent copies.
Shared receipts are checked once per distinct path, module, source and
output. Every retry must still match the original compiler's input digest.
The [full trial](restore-trial.log) passed with 123,400 checked files
and 5,744 distinct compiler receipts. It verified 32,657 private links,
avoiding 2,186,367,086 bytes of duplicate data. The temporary directory
was discarded and the live builds stayed in place.
Do not use `--restore` over a live build. The instructions in the
[linked recovery guide](../agua-elf-linked-queue-v2/README.md#recovering-the-compiler-receipts)
also apply here, with the final two compiler origins in linked-v3 and
guard-v4 order. Restoring a compiler receipt grants no kernel credit.
