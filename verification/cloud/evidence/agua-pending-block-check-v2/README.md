# Recover the queued declaration and its physical fields

The [retry](diagnostics.json) compiled all 34 targets, 2,857 modules
and 33,350 direct imports. Matching the argument head before the
remaining list closed the missing allocation case. Both x64 proofs
from [the first attempt](../agua-pending-block-check-v1/README.md)
were reused. [Origin checks](check-origins.log) hashed 35,145 files.
The [restore check](restore.json) compared the archive to the live build.

1. [The reflected check](../../../../rocq/AguaLPendingBlockCheck.v)
   verifies writes against one freshly allocated EREC interval. Loop
   entries discard it. Writes to the local base invalidate it.
2. [Soundness](../../../../rocq/AguaLPendingBlockKeep.v) proves
   extension of the old pool across a successful check_ind_decl
   starting with PoolSmall.
3. [The handoff](../../../../rocq/AguaLPendingLinked.v) now follows
   from Handoff and OrderedChecks. It derives the preservation
   condition internally, identifies a unique decoded queue and
   connects successful phase B calls to the installed groups.
4. [Source syntax](../../../../rocq/AguaLPendingSyntax.v) recovers the
   definition, theorem or opaque declaration, UTF-8 decoding and
   physical readback of the name, levels, type and body.

All eight assumption queries on the four new files reported closure.
The frontend must supply OrderedChecks. A decoded call still needs
its semantic correctness proof. No new recursive audit is claimed.
`full_port_complete=false`.
