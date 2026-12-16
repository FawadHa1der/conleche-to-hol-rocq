# From the fstat reply to the first mmap request

[The draft route](../../../../rocq/X64MainMapRoute.v) starts from the
[previous request](../agua-pending-block-check-v1/README.md) and a
compatible foreign return frame. A failed call follows three instructions
to the fallback. On success the model reads the mode and size from
the current stack, with the same descriptor, pathname and saved jobs.
A nonregular file or nonpositive signed size goes to the fallback after
13 steps. The 20-step case reaches the mmap PLT entry with all six
arguments and the pushed return address. The draft does not implement
the foreign services, read the mapped contents, or justify the fallback.

[Inspection](map.json) checks the 17 additional instructions (61 bytes),
field offsets, branch destinations and dynamic linkage in the pinned
image. The [50 static tests](x64-tests.log) include 81 binary mutations,
51 source mutations and 327,680 mode/size pairs. Run with
`X64_CHECKER_ELF` set to the pinned image.

[Selection](delta.json) uses the [request base](../agua-elf-request-rows-v1/plan.json).
The [dry run](forecast.json) identified 458 eligible compiler receipts
and five new modules in the 463-module dependency closure. Compilation
and recursive checking remain pending. `full_port_complete=false`.
