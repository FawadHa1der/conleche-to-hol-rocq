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
