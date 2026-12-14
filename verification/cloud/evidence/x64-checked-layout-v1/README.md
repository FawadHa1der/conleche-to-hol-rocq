# Checked instruction bytes for every checker chunk

The [recursive build](build.tar.gz) checked 281 project modules and
2,485 import edges. It authenticated 221 earlier compiles, compiled
14 general modules and all 46 groups, and ran one complete recursive
kernel audit of the [48 targets](plan.json). The kernel took 2,553.51
seconds and peaked at 1,543,053,312 bytes of group RSS. The assumption
categories for axioms, type-in-type, unsafe fixpoints and assumed
positivity were all empty. The kernel receipt SHA-256 is
`3f0107ad153c1869650d006e89511f5a6341acd4962f168653b58a3aa55cebe0`. All 66 receipt and
evidence hashes were checked, along with the project sources and objects
provided to the kernel. The archive was compared against the build.

## What was proved

The [grouped witnesses](../x64-checker-chunks-v1/README.md) supply 453
separate validBlock proofs, covering the checker’s entire linked text at
zero load bias. These compare 206,894 decoded instructions and 19,297
zero-width labels against the actual parsed assembly chunks. Decoding
checks the operand values, relative displacements and byte widths. Each
chunk has its own map of named destinations.

The generic proofs include X64IndexedBlocks.indexed_program and
X64LoadedExecution.loaded_execution. They show how to establish a
sized program and lift execution to current memory under explicit index,
image and frame premises. They do not discharge all those premises for
the complete checker. The [independent comparison](../x64-elf-metadata-v1/README.md)
matched the literal rows against the validated ELF.

## Remaining boundary

The global definitions and reference index, relocated entry, executable
mapping and full driver still require checking. The [segment generator](../x64-link-segments-v1/README.md)
supplies the next set of proof inputs. Hardware semantics, process
startup, the high-level logical interpretation of a successful driver
verdict and the final audits remain separate. `full_port_complete=false`.
