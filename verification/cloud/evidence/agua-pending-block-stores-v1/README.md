# Preserve earlier EREC entries across copy operations

The [build](diagnostics.json) compiled all 29 targets in a closure of
2,136 modules and 26,185 imports. It reused 2,133 compiles from
[the previous build](../agua-pending-ind-residual-v1/README.md).
[Origin checks](check-origins.log) verified 26,541 files. The
[archive verification](restore.json) compared the restored files
with the original build.

* [Store proofs](../../../../rocq/AguaLPendingBlockStores.v) track
  the leaf writers, allowing loads to see earlier copies.
* [Rule copies](../../../../rocq/AguaLPendingBlockRules.v) extend
  the argument to the rule array.
* [Block copies](../../../../rocq/AguaLPendingBlockCopy.v) preserve
  the EREC prefix across the IW and LH loops, including the save
  and restore of control slot 192.

The remaining argument must lift the local store facts to the whole
check_ind_decl execution. The [source selection](../agua-pending-source-match-v2/README.md)
and this build have 2,007 identical records in common, giving 2,851
distinct modules and 33,229 imports. Every record from the
[2,062-module audit](../agua-elf-return-trace-v2/README.md) is
unchanged. Compilation alone does not extend that audit.
`full_port_complete=false`.
