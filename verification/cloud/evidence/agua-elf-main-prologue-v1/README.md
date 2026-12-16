# Saved registers from the entry of main

The [byte comparison](prologue.json) reads the archived ELF at
file offset 1,494,160. Six PUSHes and a 328-byte stack adjustment
occupy 17 bytes at RVA 1,498,256. Their order agrees with the POPs
at the [tail](../agua-elf-tail-queue-v1/README.md). All
[16 tests](tests.log) passed, including rejection of mutations of
each of the 17 bytes and 11 source changes. Reproduce from the root
with the pinned ELF and X64_CHECKER_ELF set to its path.

```sh
cd verification/cloud
python3 -B inspect_x64_main_prologue.py --elf "$X64_CHECKER_ELF"
python3 -B -m unittest -v test_inspect_x64_main_prologue test_inspect_x64_main_callee_saves test_inspect_x64_main_return test_inspect_x64_caller
```

* [The instruction proof](../../../../rocq/X64MainPrologue.v)
  takes writable stack bytes with arbitrary old values. It derives
  the saved bytes from the actual incoming register values.
* [The loaded trace](../../../../rocq/AguaLELFMainPrologue.v)
  starts at main under the linked image and an explicit FileAt
  premise for this interval. It preserves the caller return word.
* [The job-count boundary](../../../../rocq/AguaLELFMainSetup.v)
  takes the prepared state shape and preservation of just 56 stack
  bytes. It derives the original saved vector image and return address.
* [The consistency proof](../../../../rocq/AguaLELFMainSetupWitness.v)
  supplies a prepared state satisfying both conditions. This gives
  two compatible traces. Execution from RVA 1,498,273 to 1,498,871
  remains open, including argument parsing, allocation and input.
  Startup and the external calls remain separate obligations.

The [combined plan](delta.json) extends the
[2,081-module history](../agua-pending-history-v1/README.md) with four
modules. Its 13 roots cover 2,085 modules and 25,377 direct imports.
Unpack against the [request plan](../agua-elf-print-request-v1/plan.json).
The linked assumption queries share one traversal in the last file.

These are drafts. Compilation and kernel audit are pending.
`full_port_complete=false`.
