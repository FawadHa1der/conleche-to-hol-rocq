# Prove that five writes leave the argument intact

The [previous build](../x64-rom-check-return-v4/README.md) reached the 300-second
limit on the conversion for `pins_argument`. Check the nested updates
to slots 1 and 2 first over any local state. Then use the original
`intern_argument` theorem on the exact entry state. The original five
values, memories, indices and theorem statement remain unchanged.

The [monitored trial](verified.log) checked 1,779 objects and 24,204
origin files. The changed module compiled in 3.35 seconds.
The [archive](build.tar.zst) is diagnostic only. Recompile the changed
source in the complete selection.

`proof_acceptance=false`, `full_port_complete=false`.
