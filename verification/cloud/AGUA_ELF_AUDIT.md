# Linux audit of the loaded ELF checker

Select `--profile agua-elf` in [rocq_incremental.py](rocq_incremental.py)
when the plan has exactly one target, `AguaLELFChecker`. The
[integrated plan](evidence/agua-loaded-elf-driver-v4/plan.json) has
1,333 modules. Its planned recursive check includes the byte decoder,
linked image, compiler, source driver and final heap observation.

The [281-module decoder audit](evidence/x64-checked-layout-v1/README.md)
alone took 2,553.51 seconds. A [612-module driver audit](evidence/x64-anonymous-v1/README.md)
peaked at 3,919,781,888 bytes of group RSS. These observations leave
little margin under the ordinary Agua limits of 3,600 seconds and
4 GiB. The integrated profile allows **10,800 seconds and 8 GiB** for
the single recursive `coqchk` command. These are ceilings, and the
size of the combined proof still needs measurement.

The Linux runner requires at least 15 GiB of measured headroom before
admitting that command. The 7 GiB live reserve, 0.1-second sampling,
exclusive lock, compiler limits and exact-source exceptions stay in
force. The [frozen memory review](../logs/proof-memory-admission-metric-review-20261203.json)
concerns macOS. Linux admission continues to use host availability
and visible cgroup limits with no credit for speculative reclamation.

Use the matching source pins and a fresh build directory. Omit
`--compile-only` for the audit. The build identity and kernel receipt
record the selected limits. Existing evidence and origin checks remain
unchanged. Each reused object still needs its successful Linux compiler
receipt and matching dependency objects. The audit still requires all
four assumption categories to be empty. Correspondence and project
completion require separate review.

Run the fixture tests without executing proof tools with
`python3 -B verification/cloud/test_rocq_incremental.py -v`.

## Draft dispatch and preparation proofs

[AguaLDriverPhases](../../rocq/AguaLDriverPhases.v) specializes the two
original calls to check_a and check_b, removing one unit of dispatch
fuel from each. The second call uses the first heap via seqMem and
the high-bit marker minus 2^63. The proposed equivalences keep the
nondecline test and exclude OutOfFuel on the error branch. They retain
the direct acceptance case in the pinned driver's definition. Ruling
out a direct ACCEPT from the phase A implementation needs a separate
bound on the pending count.

[AguaLDriverPreparedPins](../../rocq/AguaLDriverPreparedPins.v) uses
the successful first phase to recover the parsed records, prepared
declarations and the remaining program. That argument also applies to
phase B errors. It makes no such assertion for an early phase A failure.
The witness still leaves the subsequent pin installation, fold and
pending work to be interpreted.

These two files await compilation. The source dependency search found
1,323 modules for the phase proof and 5,082 for the preparation proof
including the phase proof. Only a coqdep-confirmed build and recursive
check can count as a kernel result. The existing agua-elf profile is
scoped to AguaLELFChecker. Neither draft establishes the full upstream
verdict correspondence.

## One recursive audit of the integrated verdict

Use `--profile agua-verdict` with the seven targets in the
[integrated plan](evidence/agua-pending-verdict-v2/README.md). Regenerate
the plan and its complete pins when the source changes. The profile
requires AguaLELFVerdict to reach AguaLELFChecker. The checker and its
dependencies must match the 1,333 source hashes and import lists in the
[v7 plan](evidence/agua-loaded-elf-driver-v7/plan.json). The runner
hashes the sorted, compact JSON object mapping each of these module names
to its pair of source digest and direct import list. The source-level
proofs above this dependency graph can change under fresh pins. All
modules still require the full source, coqdep, object and receipt checks.

The original 1,999-module verdict plan contains all 1,333 modules in v7
and all 1,040 modules in the source pending plan. Rocq 9.2's
`checklib/checkLibrary.ml` deduplicates dependencies across targets in
one recursive command. Use `--compile-only` for diagnostic builds and
reuse their successful compiler receipts under the normal checks.
For kernel evidence run one fresh integrated build without
`--compile-only`. This saves repeating the decoder and linked proofs
in a separate ELF check. The new result belongs to the integrated
build. The [interrupted run](evidence/agua-loaded-elf-driver-v7/README.md)
has no kernel receipt.

The earlier ELF command was still running at 4,700 seconds and peaked
at 5.22 GiB of sampled group RSS before the interruption. The
[reset and guard audit](evidence/agua-checker-reset-guards-v12/README.md)
took 370 seconds with a 1.62 GiB peak. Allow another ordinary Agua
hour and 2 GiB above the original ELF audit limits for the combined
work. The new ceiling is **14,400 seconds and 10 GiB**. Completion
within these limits is unmeasured. Admission requires 17 GiB of measured
headroom. The 7 GiB reserve, 0.1-second monitoring, exclusive lock,
compiler limits and existing profiles are unchanged.

The command retains the standard constant trace in the hashed
`command.log` for diagnosing long checks. It runs recursively with
`-o` and requires a single summary with all four assumption categories
empty. Progress in the log confers no credit. Only after the final
origin, library, tool, control, marker and source checks succeed can
the runner record kernel success. Compile-only builds perform the same
final checks and skip the adjacent duplicate scan reserved for entry
to the kernel. Neither mode establishes correspondence.
`full_port_complete=false`.

## Continue independent diagnostic compiles

For a large proof development run, combine `--compile-only` with
`--keep-going`. The runner still uses the verified coqdep order and
executes one compiler at a time. When coqc exits 1 with a source
location and error message in the selected file, the runner checks
the receipt, executable, inputs and log and requires the object to
be absent. It records the failure and skips dependents transitively.
Unrelated modules can still produce ordinary compiler receipts for a
future build in a fresh directory.

Read `failed_modules` in `result.json` for the receipt of each error
and `blocked_modules` for each skipped module's immediate missing
imports. The overall command fails if any module failed. A resource
stop, refused admission, bad receipt or unidentified error still
stops execution immediately. The option cannot run a kernel audit
or issue a partial certificate. Without it, the first failure ends
the build as before.

## Locating slow proof steps

In [the first combined compile](evidence/agua-pending-verdict-v5/README.md)
a compiler hit 300 seconds with no location in its log. New
`--compile-only --keep-going` builds pass `-time` to coqc to record
completed commands and source offsets in the existing hashed log.
The last completed command can narrow the search after a timeout.
A source failure still requires an explicit compiler diagnostic, and a
resource stop still stops the entire job.

The command is reconstructed from the original build identity on every
reuse. New receipts must bind that identity, its plan, pins and helper
snapshots. Older receipts retain their exact command. No timing switch
is passed to coqchk or to ordinary compilation.
