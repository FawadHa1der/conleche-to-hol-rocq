# Complete numeric link compilation

A fresh [569-module build](build.tar.gz) compiled all 65 new modules
and authenticated 504 earlier compiler outputs across 6,429 import
edges. The [review](review.json) checked all 70 command receipts,
707 distinct command inputs, the source pins and compiled objects.
The final X64CheckerLink compilation took 49.43 seconds and peaked
at 770,908,160 bytes of group RSS.

The [generator](../x64-link-segments-v3/README.md) supplies the 46
segment files and the final link file. The final compiler log printed
“Closed under the global context” for all three conclusions.

- checker_index builds one index of all label definitions in the sized
  program. All 453 blocks satisfy VerifiedBlocks using that index.
  The exclusive end is 2,633,170 with text beginning at 1,500,476.
- checker_entry locates ca_start at virtual address 1,675,062.
- checker_parsed identifies the exact ordered checkerChunks of the
  pinned assembly, including the final chunk with the data section.

Other [targets](plan.json) include the relocation theorem, transfer
from symbolic to numerical branch execution, ELF mapping and ABI call,
and simultaneous realizability of the four file slices. The
[literal readback](../x64-elf-metadata-v1/README.md) compared them
with the actual PIE. This build does not yet compose the full driver.

The prior [281-module audit](../x64-checked-layout-v1/README.md)
covered the separate local blocks. This larger build deliberately used
compile-only mode. The link and new theorems require recursive kernel
checking. `full_port_complete=false`.
