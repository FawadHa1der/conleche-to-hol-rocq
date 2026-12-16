# Close, region allocation and checker calls

[Static inspection](inspection.json) matched 104 bytes and 26
instructions across seven ranges in the pinned x64 ELF. It checks
the read, close and mmap imports, the mapped flag in BSS and the
region size constant. All [60 main inspection tests](x64-tests.log)
passed. To repeat from `verification/cloud` set `X64_CHECKER_ELF`
to the pinned file and run

```sh
python3 -B inspect_x64_main_region.py --elf "$X64_CHECKER_ELF"
python3 -B -m unittest -v test_inspect_x64_main*.py
```

The [selection](delta.json) uses the
[request base](../agua-elf-request-rows-v1/plan.json). Nine new
sources join 477 existing modules with 6,413 direct imports in total.
The two targets are X64MainRegionChain and X64MainReadEOF.

The draft follows both close returns through the region request and
a successful service frame, the hint loop and the serial or phase A
checker CALL. The separate buffered read path reaches close on EOF
or the capacity test on a positive result. The code still assumes
service responses, stack and writable memory conditions. The first
buffered read, input contents and ownership and the actual service
implementations are open.

This is a static selection. No new compiler or recursive checking
credit is claimed. `full_port_complete=false`.
