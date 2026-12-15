# Live value groups and pending records

The [plan](plan.json) covers 1,974 modules, 23,655 imports and six targets.
It extends the [per-item plan](../agua-pending-checks-v1/README.md) with
390 modules. Two older sources change to carry the live record pool
through a successful phase B traversal. Neither plan has run. These are
source pins pending coqdep, compilation and kernel checking.

## What the statements require

The pinned ConAgua revision is
`25e131275d8e9df910c725eb770326f10a25a04e`.

* [AguaLEnvRec](../../../../rocq/AguaLEnvRec.v) decodes the group, its
  constant header, parameter names and value as in
  [EnvRec.lean](https://github.com/leanprover/con-agua/blob/25e131275d8e9df910c725eb770326f10a25a04e/ConAgua/Arena/EnvRec.lean#L66-L151).
  [AguaLEnvInstallValue](../../../../rocq/AguaLEnvInstallValue.v) relates
  the actual pointer returned by `install_value` to the input fields.
  The pool size condition and a valid kind tag are explicit premises.
* [AguaLPendingDecode](../../../../rocq/AguaLPendingDecode.v) follows
  [DeclBase.lean](https://github.com/leanprover/con-agua/blob/25e131275d8e9df910c725eb770326f10a25a04e/ConAgua/Arena/DeclBase.lean#L31-L48).
  The first word is an offset into the live EREC prefix. The second
  records the declaration position. The third records visibility.
  The declaration position may differ from the pending index.
* [AguaLPendingLoaded](../../../../rocq/AguaLPendingLoaded.v) starts
  with the empty queue. [AguaLPendingAppendCall](../../../../rocq/AguaLPendingAppendCall.v)
  covers `pend_push` when the incoming queue is related and the new
  pointer already decodes. [AguaLPendingPool](../../../../rocq/AguaLPendingPool.v)
  selects the 582 reachable function names starting at `check_pending_go`.
  The key check computes the protection test on the original program.
* [AguaLPendingDecodedCalls](../../../../rocq/AguaLPendingDecodedCalls.v)
  connects those decoded records to the arguments and actual call heaps
  of `check_value_group`. Whether each pointer decodes after the full
  installation fold and which declarations should be checked remain
  separate obligations.

## Reuse

Use the [ELF source roots](../agua-loaded-elf-driver-v4/README.md)
and profile `agua` for compilation. With a complete ELF build, the
reset guards, the anonymous-name build and the push/writer repair,
1,734 module entries have matching source and import records. Reuse
requires the independent receipt and dependency-object checks in the
incremental driver. The broader [installation plan](../agua-elf-installation-v1/README.md)
also covers the prepared declaration rows.

`full_port_complete=false`.
