(** One assumption traversal for the whole selection. The report
    must print a closed context before any kernel review. *)
From ConLeche Require Import AguaLInstallSource
  X64InstallCountBytes
  X64InstallCountRead
  X64InstallCountSteps
  X64InstallCount
  X64DriverAllPins.

Print Assumptions ConLeche.AguaLInstallSource.AguaLInstallSource.install_tail_shape
  ConLeche.AguaLInstallSource.AguaLInstallSource.response_call
  ConLeche.AguaLInstallSource.AguaLInstallSource.final_response
  ConLeche.AguaLInstallSource.AguaLInstallSource.compact_response
  ConLeche.AguaLInstallSource.AguaLInstallSource.fold_response
  ConLeche.AguaLInstallSource.AguaLInstallSource.first_load
  ConLeche.AguaLInstallSource.AguaLInstallSource.install_response
  ConLeche.AguaLInstallSource.AguaLInstallSource.advanced_argument
  ConLeche.AguaLInstallSource.AguaLInstallSource.intern_argument
  ConLeche.X64InstallCountBytes.X64InstallCountBytes.count_jump
  ConLeche.X64InstallCountBytes.X64InstallCountBytes.install_args
  ConLeche.X64InstallCountBytes.X64InstallCountBytes.compare_piece
  ConLeche.X64InstallCountBytes.X64InstallCountBytes.count_piece
  ConLeche.X64InstallCountBytes.X64InstallCountBytes.compare_slice
  ConLeche.X64InstallCountBytes.X64InstallCountBytes.chunk100_slice
  ConLeche.X64InstallCountBytes.X64InstallCountBytes.count_slice
  ConLeche.X64InstallCountBytes.X64InstallCountBytes.compare_op_0
  ConLeche.X64InstallCountBytes.X64InstallCountBytes.compare_op_5
  ConLeche.X64InstallCountBytes.X64InstallCountBytes.count_op_0
  ConLeche.X64InstallCountBytes.X64InstallCountBytes.count_op_6
  ConLeche.X64InstallCountBytes.X64InstallCountBytes.count_op_13
  ConLeche.X64InstallCountBytes.X64InstallCountBytes.count_op_16
  ConLeche.X64InstallCountRead.X64InstallCountRead.count_location
  ConLeche.X64InstallCountRead.X64InstallCountRead.checked_count_size
  ConLeche.X64InstallCountRead.X64InstallCountRead.abi_count_size
  ConLeche.X64InstallCountRead.X64InstallCountRead.count_metadata
  ConLeche.X64InstallCountSteps.X64InstallCountSteps.count_flag
  ConLeche.X64InstallCountSteps.X64InstallCountSteps.count_guard_steps
  ConLeche.X64InstallCountSteps.X64InstallCountSteps.count_address
  ConLeche.X64InstallCountSteps.X64InstallCountSteps.count_success_steps
  ConLeche.X64InstallCount.X64InstallCount.slot_three_keeps
  ConLeche.X64InstallCount.X64InstallCount.count_error
  ConLeche.X64InstallCount.X64InstallCount.count_found
  ConLeche.X64InstallCount.X64InstallCount.load_count
  ConLeche.X64DriverAllPins.X64DriverAllPins.pins_argument
  ConLeche.X64DriverAllPins.X64DriverAllPins.pins_source
  ConLeche.X64DriverAllPins.X64DriverAllPins.count_ready
  ConLeche.X64DriverAllPins.X64DriverAllPins.after_all_pins
  ConLeche.X64DriverAllPins.X64DriverAllPins.execute_all_pins
  ConLeche.X64DriverAllPins.X64DriverAllPins.after_prepare
  ConLeche.X64DriverAllPins.X64DriverAllPins.abi_install.
