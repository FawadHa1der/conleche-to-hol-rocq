(** One assumption traversal for the whole selection. The report
    must print a closed context before any kernel review. *)
From ConLeche Require Import X64CheckASibling
  X64CheckASiblingRun
  X64InstallFoldBytes
  X64InstallFoldCall
  X64InstallFoldRun
  X64DriverInstallFold
  X64InstallFoldSource.

Print Assumptions ConLeche.X64CheckASibling.X64CheckASibling.sibling_entry
  ConLeche.X64CheckASibling.X64CheckASibling.saved_word
  ConLeche.X64CheckASibling.X64CheckASibling.sibling_restored
  ConLeche.X64CheckASiblingRun.X64CheckASiblingRun.sibling_space
  ConLeche.X64CheckASiblingRun.X64CheckASiblingRun.run_sibling
  ConLeche.X64CheckASiblingRun.X64CheckASiblingRun.sibling_at
  ConLeche.X64CheckASiblingRun.X64CheckASiblingRun.sibling_cases
  ConLeche.X64InstallFoldBytes.X64InstallFoldBytes.after_fold
  ConLeche.X64InstallFoldBytes.X64InstallFoldBytes.fold_piece
  ConLeche.X64InstallFoldBytes.X64InstallFoldBytes.fold_slice
  ConLeche.X64InstallFoldBytes.X64InstallFoldBytes.fold_op_0
  ConLeche.X64InstallFoldBytes.X64InstallFoldBytes.fold_op_7
  ConLeche.X64InstallFoldBytes.X64InstallFoldBytes.fold_op_12
  ConLeche.X64InstallFoldBytes.X64InstallFoldBytes.fold_op_19
  ConLeche.X64InstallFoldBytes.X64InstallFoldBytes.fold_op_23
  ConLeche.X64InstallFoldBytes.X64InstallFoldBytes.fold_op_29
  ConLeche.X64InstallFoldCall.X64InstallFoldCall.before_burn
  ConLeche.X64InstallFoldCall.X64InstallFoldCall.fold_carry
  ConLeche.X64InstallFoldCall.X64InstallFoldCall.fold_branch
  ConLeche.X64InstallFoldCall.X64InstallFoldCall.fold_call
  ConLeche.X64InstallFoldCall.X64InstallFoldCall.fold_zero
  ConLeche.X64InstallFoldCall.X64InstallFoldCall.fold_transfer
  ConLeche.X64InstallFoldRun.X64InstallFoldRun.fold_binding
  ConLeche.X64InstallFoldRun.X64InstallFoldRun.fold_incoming
  ConLeche.X64InstallFoldRun.X64InstallFoldRun.run_fold
  ConLeche.X64InstallFoldRun.X64InstallFoldRun.fold_cases
  ConLeche.X64DriverInstallFold.X64DriverInstallFold.after_fold_ready
  ConLeche.X64DriverInstallFold.X64DriverInstallFold.after_fold_halt
  ConLeche.X64DriverInstallFold.X64DriverInstallFold.install_fold
  ConLeche.X64DriverInstallFold.X64DriverInstallFold.abi_fold
  ConLeche.X64InstallFoldSource.X64InstallFoldSource.checked_reply
  ConLeche.X64InstallFoldSource.X64InstallFoldSource.checked_error
  ConLeche.X64InstallFoldSource.X64InstallFoldSource.checked_halt
  ConLeche.X64InstallFoldSource.X64InstallFoldSource.checked_compact.
