# Sequential output and return to the caller

[The draft](../../../../rocq/AguaLELFMainReturn.v) starts at the
signed job-count load with a prepared image, allocation, input and
stack. It [writes the incoming word](../../../../rocq/AguaLELFCallerWord.v)
in backing memory and retains it through setup. For fewer than two
jobs it follows the sequential checker to the output jump, admits a
foreign output transition and resumes the decoder for at most four
more instructions. The statement gives the caller PC, the RAX status
and the source conditions for 0, 1, 2 and 3.

The [byte argument proof](../../../../rocq/AguaLELFPrintBytes.v)
identifies the import using the relocation row. The [external service](../../../../rocq/X64OutputService.v)
is specified using machine registers and memory. It must produce
the indicated bytes and return with the stated stack and code
preservation. A [mathematical model](../../../../rocq/X64OutputServiceModel.v)
witnesses the contract given distinct addresses for puts and printf.
Observed IO on a real system, library failure, loader behavior,
startup, the parallel branch and process termination remain open.

The [selection](delta.json) includes every entry from the [grouped
request](../agua-elf-request-group-v1/README.md). Its nine targets
cover 2,060 modules and 25,031 direct imports. The five additional
files are selected by the new return theorem. Check the 47 modules
outside the [audited verdict closure](../agua-pending-verdict-v10/README.md)
together. The four new linked return claims share an assumptions
query. To materialize the plan in this directory run

```sh
python3 -B ../../rocq_plan_delta.py unpack ../agua-elf-print-request-v1/plan.json inputs delta.json
```

[39 static checks](static-tests.log) passed. The [service tests](../../test_x64_output_service.py)
compare the ELF slots and all eight literals, the two puts payloads,
the reachable unsigned format and 480 combinations of reason and
prefix. The combinations exercise formatting independently of the
reachable class for a given message. Repeat from verification/cloud
with the pinned upstream checkout and archived checker available.

```sh
export X64_CHECKER_ELF=/workspace/.proof-native/recovery/archived-checker-v2.elf
export X64_CHECKER_GROUPS=/workspace/.proof-native/agua-pending-verdict-v9
python3 -B -m unittest -v test_x64_output_service test_inspect_x64_request_image test_inspect_x64_whole_guard test_inspect_x64_output test_inspect_x64_caller test_inspect_x64_plt test_x64_output_literals test_inspect_x64_main_return
```

[Compilation](diagnostics.json) reused all 2,013 checked dependencies
and added 15 successful compiles. X64OutputPaths line 152 rewrote
the register value in the starting state as well as in the test,
blocking 31 further modules. [Origin validation](check-origins.log)
checked 24,295 files for the 2,028 successful compiles.
[Retry](../agua-elf-main-return-v2/delta.json) with the test proved
separately. The full plan and pins are also in build.tar.gz.
The return theorem and recursive checking remain pending.
`full_port_complete=false`.
