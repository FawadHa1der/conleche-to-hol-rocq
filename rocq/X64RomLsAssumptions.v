(** One assumption traversal for the whole selection. The report
    must print a closed context before any kernel review. *)
From ConLeche Require Import AguaLReservedTail
  X64RomLsBytes
  X64RomLsFrame
  X64RomLsCall
  X64RomLsRun
  X64RomLsRestore
  X64DriverRomLs.

Print Assumptions ConLeche.AguaLReservedTail.AguaLReservedTail.reserved_tail
  ConLeche.AguaLReservedTail.AguaLReservedTail.guarded_step
  ConLeche.AguaLReservedTail.AguaLReservedTail.store_step
  ConLeche.AguaLReservedTail.AguaLReservedTail.execute_tail
  ConLeche.AguaLReservedTail.AguaLReservedTail.finish_pair
  ConLeche.AguaLReservedTail.AguaLReservedTail.publish_ok
  ConLeche.AguaLReservedTail.AguaLReservedTail.room_call
  ConLeche.AguaLReservedTail.AguaLReservedTail.room_walk
  ConLeche.AguaLReservedTail.AguaLReservedTail.accept_same
  ConLeche.AguaLReservedTail.AguaLReservedTail.reserved_room
  ConLeche.X64RomLsBytes.X64RomLsBytes.ls_address
  ConLeche.X64RomLsBytes.X64RomLsBytes.after_ls_address
  ConLeche.X64RomLsBytes.X64RomLsBytes.ls_piece
  ConLeche.X64RomLsBytes.X64RomLsBytes.ls_image
  ConLeche.X64RomLsBytes.X64RomLsBytes.ls_step
  ConLeche.X64RomLsBytes.X64RomLsBytes.ls_rel
  ConLeche.X64RomLsBytes.X64RomLsBytes.ls_op_0
  ConLeche.X64RomLsBytes.X64RomLsBytes.ls_op_4
  ConLeche.X64RomLsBytes.X64RomLsBytes.ls_op_11
  ConLeche.X64RomLsBytes.X64RomLsBytes.ls_op_18
  ConLeche.X64RomLsBytes.X64RomLsBytes.ls_op_22
  ConLeche.X64RomLsBytes.X64RomLsBytes.ls_op_28
  ConLeche.X64RomLsFrame.X64RomLsFrame.ls_carry
  ConLeche.X64RomLsFrame.X64RomLsFrame.ls_entry
  ConLeche.X64RomLsCall.X64RomLsCall.ls_prepare
  ConLeche.X64RomLsCall.X64RomLsCall.ls_exhausted_steps
  ConLeche.X64RomLsCall.X64RomLsCall.ls_call_steps
  ConLeche.X64RomLsCall.X64RomLsCall.ls_transfer
  ConLeche.X64RomLsRun.X64RomLsRun.ls_lookup
  ConLeche.X64RomLsRun.X64RomLsRun.ls_label
  ConLeche.X64RomLsRun.X64RomLsRun.ls_frame
  ConLeche.X64RomLsRun.X64RomLsRun.ls_incoming
  ConLeche.X64RomLsRun.X64RomLsRun.ls_stack
  ConLeche.X64RomLsRun.X64RomLsRun.ls_depth
  ConLeche.X64RomLsRun.X64RomLsRun.run_ls
  ConLeche.X64RomLsRun.X64RomLsRun.ls_rax
  ConLeche.X64RomLsRun.X64RomLsRun.ls_cases
  ConLeche.X64RomLsRestore.X64RomLsRestore.reserved_slot
  ConLeche.X64RomLsRestore.X64RomLsRestore.ls_restored
  ConLeche.X64DriverRomLs.X64DriverRomLs.vector_room
  ConLeche.X64DriverRomLs.X64DriverRomLs.returned_tail
  ConLeche.X64DriverRomLs.X64DriverRomLs.list_failed
  ConLeche.X64DriverRomLs.X64DriverRomLs.list_value
  ConLeche.X64DriverRomLs.X64DriverRomLs.after_second
  ConLeche.X64DriverRomLs.X64DriverRomLs.extend_paired
  ConLeche.X64DriverRomLs.X64DriverRomLs.mapped_list.
