# Translate the physical queue to source records

[The retry](diagnostics.json) compiled all 3,021 modules and 35,243
direct imports. [Origin checks](check-origins.log) hashed 37,027 files.
[Archival checks](restore.json) verified the restored build.

[translate](../../../../rocq/AguaLPendingRichQueue.v) gives a unique
ordered list of CachedPending records for the prepared declarations.
It derives each source value group, position and visibility from
QueueSyntax. The uniqueness induction now rewrites the specific head
equality. The walk corollary still requires showing that each observed
decoded call yields a successful source fresh check.

This is a compiler result. The source correspondence and larger
recursive audit remain open. `full_port_complete=false`.
