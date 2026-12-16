# Recursive check of x64 read, growth and region paths

The [kernel receipt](kernel-receipt.json) records exit zero in
126.83 seconds. All four [assumption categories](kernel-summary.txt)
are empty. One recursive invocation selected X64MainReadChain,
X64MainGrowWitness and X64MainRegionChain, with their full closure
of 506 modules and 6,788 direct imports. [Inspection](inspect.log)
verified 1,019 kernel inputs and 6,867 compiler origin files.
The 1,197 samples give peak RSS of 3,875,287,040 bytes.

The fallback theorem follows the second file status request, size
selection and initial allocation to the first read. The growth
example supplies modeled reads and allocation with space for twice
the input length. It preserves the byte prefix across moving buffers
and reaches close on EOF. The separate region chain uses a compatible
close reply and allocation to reach the checker call. The proofs
retain service, image, separation, stack and size hypotheses.
Actual Linux and libc services, whole-file execution from startup
and checker equivalence remain open.

The [archive](build.tar.gz) contains the exact staged sources,
driver, markers, commands, samples, receipt and result. Its
[checksum](build.tar.gz.sha256) is relative to the repository root.
Objects are preserved in [the compiler lineage](../x64-main-read-local-v3/README.md).
The [delta](delta.json) uses the [request base](../agua-elf-request-rows-v1/plan.json).
Run `python3 -B inspect.py` here with those original builds. The
[launch](launch-tool-return.json) and [terminal record](terminal-tool-return.json)
match. `full_port_complete=false`.
