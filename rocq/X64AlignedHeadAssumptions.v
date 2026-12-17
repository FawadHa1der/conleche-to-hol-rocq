(** One assumption traversal for the whole selection. The report
    must print a closed context before any kernel review. *)
From ConLeche Require Import X64AlignedPrefix
  X64GuardNumericBytes
  X64GuardNumericRun
  X64GuardNumericABI
  X64ReaderAfterGuard
  X64GuardNumericSplit
  X64DriverCheckAHead.

Print Assumptions ConLeche.X64AlignedPrefix.X64AlignedPrefix.aligned_then
  ConLeche.X64AlignedPrefix.X64AlignedPrefix.aligned_drive
  ConLeche.X64AlignedPrefix.X64AlignedPrefix.aligned_split
  ConLeche.X64GuardNumericBytes.X64GuardNumericBytes.image_offset
  ConLeche.X64GuardNumericBytes.X64GuardNumericBytes.image_relative
  ConLeche.X64GuardNumericBytes.X64GuardNumericBytes.mapped_bytes
  ConLeche.X64GuardNumericBytes.X64GuardNumericBytes.numeric_piece
  ConLeche.X64GuardNumericBytes.X64GuardNumericBytes.entry_step
  ConLeche.X64GuardNumericBytes.X64GuardNumericBytes.mode_step
  ConLeche.X64GuardNumericBytes.X64GuardNumericBytes.head_step
  ConLeche.X64GuardNumericBytes.X64GuardNumericBytes.entry_below
  ConLeche.X64GuardNumericBytes.X64GuardNumericBytes.entry_call
  ConLeche.X64GuardNumericBytes.X64GuardNumericBytes.mode_below
  ConLeche.X64GuardNumericBytes.X64GuardNumericBytes.mode_to_setup
  ConLeche.X64GuardNumericBytes.X64GuardNumericBytes.guard_below
  ConLeche.X64GuardNumericBytes.X64GuardNumericBytes.guard_negative_input
  ConLeche.X64GuardNumericBytes.X64GuardNumericBytes.guard_negative_pins
  ConLeche.X64GuardNumericRun.X64GuardNumericRun.entry_scratch
  ConLeche.X64GuardNumericRun.X64GuardNumericRun.entry_saves
  ConLeche.X64GuardNumericRun.X64GuardNumericRun.entry_first_call
  ConLeche.X64GuardNumericRun.X64GuardNumericRun.mode_body
  ConLeche.X64GuardNumericRun.X64GuardNumericRun.guard_body
  ConLeche.X64GuardNumericRun.X64GuardNumericRun.first_eleven
  ConLeche.X64GuardNumericRun.X64GuardNumericRun.six_mode
  ConLeche.X64GuardNumericRun.X64GuardNumericRun.seven_guard
  ConLeche.X64GuardNumericRun.X64GuardNumericRun.aligned_guard
  ConLeche.X64GuardNumericABI.X64GuardNumericABI.external_pc
  ConLeche.X64GuardNumericABI.X64GuardNumericABI.reader_store_call
  ConLeche.X64GuardNumericABI.X64GuardNumericABI.reader_alignment
  ConLeche.X64GuardNumericABI.X64GuardNumericABI.guard_post_drive
  ConLeche.X64GuardNumericABI.X64GuardNumericABI.reader_guard_drive
  ConLeche.X64ReaderAfterGuard.X64ReaderAfterGuard.through_guard
  ConLeche.X64ReaderAfterGuard.X64ReaderAfterGuard.after_guard
  ConLeche.X64GuardNumericSplit.X64GuardNumericSplit.store_inputs
  ConLeche.X64GuardNumericSplit.X64GuardNumericSplit.early_inside
  ConLeche.X64GuardNumericSplit.X64GuardNumericSplit.split_guard
  ConLeche.X64GuardNumericSplit.X64GuardNumericSplit.outside_continues
  ConLeche.X64DriverCheckAHead.X64DriverCheckAHead.mapped_head.
