# Prepared checker tail and pending queue

The [prior compile](../agua-elf-return-trace-v1/README.md) is the Linux
origin. This draft retains all 2,062 entries verbatim and adds ten,
including four existing guard and prefix modules. The plan has 2,072
modules, 25,194 direct imports and eleven targets. Reconstruct
[the delta](delta.json) with rocq_plan_delta.py and the
[request plan](../agua-elf-print-request-v1/plan.json).

AguaLPendingOriginStep follows a successful install_decl_step. If the
count increases, the three physical words are the promoted group
pointer, the absolute declaration index and the incoming visibility.
The witness includes the calls on the actual intermediate states,
from and_pin_ok to scratch_drop. Older live slots survive. The ordered
fold proof uses this to bound each rank, prove strict increase, and
relate every live slot to an earlier enqueue. The driver obtains the
zero count from the loaded heap and carries the result to the phase B
check_value_group calls. Decoding the promoted EREC and proving value
checking semantics are separate obligations.

X64MainCalleeSaves and AguaLELFTailABI follow the prepared sequential
route from the job-count load to the first instruction of print_verdict,
before its PUSH. They retain the six nonvolatile register values,
stack alignment, caller return word and verdict arguments. The accepting
pair is related to the queue and the phase B final memory on the same
run. The job count, space, image and caller conditions still apply.
This does not cover startup, external I/O or unconditional termination.

The [saved words](saved-words.json) match the archived ELF.
[Thirteen tests](tests.log) passed, including rejection of 20 byte
mutations and 13 source mutations. Reproduce from verification/cloud
with X64_CHECKER_ELF set to the archived checker path.

```sh
python3 -B inspect_x64_main_callee_saves.py --elf "$X64_CHECKER_ELF"
python3 -B -m unittest -v test_inspect_x64_main_callee_saves test_inspect_x64_main_return test_inspect_x64_caller
```

The compiler [stopped](diagnostics.json) at the five-minute limit while
extracting equality of singleton heads in AguaLPendingOriginDriver.
The eight new compiles and 1,676 reused compiles passed a separate
[origin check](check-origins.log) of 20,707 files. The timeout and
subsequent modules have no marker here. The build archive has the
original inputs, timed log, command receipts and samples. Run review.py
on the native build directory to reproduce the diagnostic.

The [retry](../agua-pending-erec-suffix-v2/delta.json) projects the
head with f_equal and uses the marker bound directly. This shares a
single lemma across both drivers and the prepared frontend. No timeout
or memory policy changed. No kernel audit ran for this diagnostic.
`full_port_complete=false`.
