# The 180-slot hint loop

[The comparison](loop.json) checks main after successful mmap at RVA
1,498,752. The [earlier inspection](../agua-elf-main-argv-v1/README.md)
located this interval and the 44-byte request block. The file contains
180 slots, each 34,359,738,368 bytes long. The word area starts at
68,719,476,736. Its end is 16 bytes below the region limit.

* [Entry](../../../../rocq/X64MainLoopEntry.v) loads the three constant
  cells and the stack's region pointer. The taken JMP skips five bytes
  of padding and the advance block.
* [The update](../../../../rocq/X64MainAdvance.v) extends successful PLT
  execution with the missing register DEC instruction only on failure
  to decode. It preserves CF. [The ranges](../../../../rocq/X64MainLoop.v)
  compute the unsigned aligned start and end for a fitting region.
* [The CALL paths](../../../../rocq/X64MainLoopChain.v) expose the
  arguments, live loop registers, return slot and complete memory
  update. [The loop](../../../../rocq/X64MainLoopRun.v) stitches the
  initial 23 instructions, 179 subsequent 14-instruction paths and
  the final five instructions to the job-count PC. Each of the 180
  requests is followed by an explicit service relation and a decoded
  RET. Adjacent ranges are disjoint. The stack pointer, R14, R15 and
  all memory outside the CALL slot survive the loop.

The execution statement requires the ELF slices, readable stack slots,
a fitting allocation, the image frame and a service that can reach
RET with memory, stack pointer and nonvolatile registers preserved.
It is existential for each input bit stream. The example redirects
to one C3 byte in the loaded image to witness the service assumption.
Real symbol resolution and madvise behavior remain open. The earlier
441 bytes between the strncmp return PC and successful region setup,
including the input and allocation services, remain separate work.

[29 tests](tests.log) passed. The new comparisons include 70 code
bytes, five skipped bytes, 32 literal data bytes, the RET witness,
32 source mutations and 1,440 sampled cursors. Reproduce from the root
with `X64_CHECKER_ELF` set to the archived ELF.

```sh
cd verification/cloud
python3 -B inspect_x64_main_loop.py --elf "$X64_CHECKER_ELF"
python3 -B -m unittest -v test_inspect_x64_main_loop test_inspect_x64_main_advise test_inspect_x64_main_setup test_inspect_x64_main_prologue test_inspect_x64_main_callee_saves test_inspect_x64_main_return test_inspect_x64_caller
```

The [combined plan](delta.json) unpacks against the
[request plan](../agua-elf-print-request-v1/plan.json) to 2,096 modules
with 25,565 imports. The loop target includes the earlier hint target.
The new files are drafts pending compilation and recursive checking.
`full_port_complete=false`.
