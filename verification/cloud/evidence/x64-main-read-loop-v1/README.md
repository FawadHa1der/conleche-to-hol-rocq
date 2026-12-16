# Buffered reads through EOF

The [read loop inspection](inspection.json) matched 48 bytes and 16
instructions. All [69 main-path tests](x64-tests.log) passed. The
new cases exercise 3,071 combinations of read splits and capacities,
including the exact-fill branch. From `verification/cloud`, point
`X64_CHECKER_ELF` at the pinned ELF and run

```sh
python3 -B inspect_x64_main_read_loop.py --elf "$X64_CHECKER_ELF"
python3 -B -m unittest -v test_inspect_x64_main*.py
```

The [draft selection](delta.json) uses the
[request base](../agua-elf-request-rows-v1/plan.json) and extends the
[first read](../x64-main-read-fallback-v1/README.md) to 480 modules
and 6,321 imports. X64MainReadWitness includes the loop proof.

For a finite list of positive chunks whose total length is strictly
below capacity, the loop follows each request to the next one, stops
at EOF and preserves the full input prefix through close. The sample
services model writes to a buffer above the image and below the call
slot. They use an existing RET and do not implement libc or Linux.
Exact fill reaches the allocation growth branch. The five drafts
still need compilation and recursive checking. `full_port_complete=false`.
