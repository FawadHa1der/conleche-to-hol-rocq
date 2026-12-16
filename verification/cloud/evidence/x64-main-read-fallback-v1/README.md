# From the mmap fallback to the first buffered read

The [image inspection](inspection.json) checked 111 bytes and 26
instructions of the pinned x64 ELF, including the existing read call.
All [65 main inspection tests](x64-tests.log) passed. With
`X64_CHECKER_ELF` set to the pinned image, run these from `verification/cloud`.

```sh
python3 -B inspect_x64_main_read_fallback.py --elf "$X64_CHECKER_ELF"
python3 -B -m unittest -v test_inspect_x64_main*.py
```

The [draft](delta.json) uses the [request base](../agua-elf-request-rows-v1/plan.json)
and the [read request](../x64-main-region-v1/README.md).
The X64MainReadChain target selects 475 modules and 6,233 imports.
The proof traces the repeated fstat call, size selection, malloc, the
null return branch and a 14-byte prefixed NOP before the first read.
It handles the NOP only when the existing executor returns Invalid.

The caller assumes compatible service returns and a readable st_size
word at stack offset 240 even after failed fstat. Allocator ownership,
actual bytes read and the remaining loop are open. These seven modules
await compilation and kernel checking. `full_port_complete=false`.
