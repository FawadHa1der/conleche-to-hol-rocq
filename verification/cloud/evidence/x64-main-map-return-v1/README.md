# Mapping failure or a request to close the descriptor

[The return draft](../../../../rocq/X64MainMapReturn.v) assumes the
[previous mmap request](../x64-main-first-map-v1/README.md), a compatible
return frame and preservation of the size register. It splits the full
64-bit result at MAP_FAILED. The failure path reaches the common fallback
after three steps. The success path saves the mapping pointer and reaches
the close PLT entry in six steps including RET. The real service effects
and the caller after close remain open.

[Static inspection](close.json) checks the five instructions at the
return address, the close linkage and two subsequent instructions. The
latter flag write and jump have no execution claim. The [55 tests](x64-tests.log)
include 47 more binary mutations, 28 source mutations and six pointer
cases. [Selection](delta.json) uses the [request base](../agua-elf-request-rows-v1/plan.json).
Compilation and recursive checking remain pending. `full_port_complete=false`.
