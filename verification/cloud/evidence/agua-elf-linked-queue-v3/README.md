# Reduce the frontend heap projection before rewriting the marker

[The previous diagnostic](../agua-elf-linked-queue-v2/README.md)
stopped the dependency chain at AguaLPendingFrontend. The revised
proof reduces the heap projection on the record with restored caller
locals. The theorem, dependency list and other 5,510 input sources
are unchanged. [Plan](delta.json) uses the
[request base](../agua-elf-request-rows-v1/plan.json).
[Receipt selection](forecast.json) found 5,508 eligible compiles and
three missing ones. Compilation and recursive checking remain open.
`full_port_complete=false`.
