# Concrete checker link witnesses

[The generator](../../checker_link_segments.py) reads the pinned group
manifest and regenerates all groups in memory to check the source and
layout before producing 46 segment proofs and a proposed global proof.
The [manifest](manifest.json) fixes the digests of these 47 inputs.
Rebuild after [extracting the layout](../x64-whole-layout-v1/README.md)
and [preparing the groups](../x64-checker-chunks-v1/README.md).

```sh
python3 -B verification/cloud/test_checker_link_segments.py -v
python3 -B verification/cloud/checker_link_segments.py --output /workspace/.proof-native/checker-link-segments-v1
```

Use a fresh output directory. The [three finite tests](tests.log) cover
all 453 spans in parser order, the 46 concatenated lists, the 1,132,694
byte extent, the actual ca_start offset 174,586 and negative cases
including a wrong entry, gaps, reordering and partial coverage.

The local proof obligations include each label's computed offset in its
own parsed block and each referenced label's presence in the local table.
Adjacent segment boundaries must unify. The proposed global computation
builds a single index of unique definitions and checks all references.
It checks the entry at address 1,675,062. Address 1,500,476 is the
first text byte at ca_start_a.

This evidence covers source generation only. The proofs require
X64TargetRefs and X64LinkSegments, all generated groups and the
original X64Artifact modules. Compilation, recursive kernel checking,
loaded execution and hardware correspondence are separate obligations.
The identification of the bytes with ELF and assembly remains an external
inspection. `full_port_complete=false`.
