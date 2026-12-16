# Exact fill and buffer growth

The [image comparison](inspection.json) matches another 36 bytes
and ten instructions, including the realloc PLT displacement and both
failure targets. The [75 main-path tests](x64-tests.log) include
2,764 short-read and growth cases. With `X64_CHECKER_ELF` pointing to
the pinned ELF, run these commands from `verification/cloud`.

```sh
python3 -B inspect_x64_main_grow.py --elf "$X64_CHECKER_ELF"
python3 -B -m unittest -v test_inspect_x64_main*.py
```

The [selection](delta.json) extends the [read loop](../x64-main-read-loop-v1/README.md)
using the [request base](../agua-elf-request-rows-v1/plan.json). It contains
487 modules and 6,471 imports. The sample copy bound now permits filling
the entire request. Earlier callers still have a strict bound.

The caller compares capacity to the sign boundary, requests twice the
old size, tests the returned pointer and resumes reading at the old
length. The success proof preserves the prefix even when the buffer
moves. It requires compatible read, resize and close responses.
The witness supplies modeled responses with enough room for twice
the input length below the call slot. Linux and libc behavior are open.
The seven new drafts and the revised copy proof await compilation and
recursive checking. `full_port_complete=false`.
