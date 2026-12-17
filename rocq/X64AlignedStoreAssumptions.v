(** One assumption traversal for the whole selection. The report
    must print a closed context before any kernel review. *)
From ConLeche Require Import X64StoreNumericBytes
  X64StoreNumericRun
  X64StoreNumericTail
  X64StoreNumericImage
  X64StoreNumericSplit
  X64ReaderAfterStores
  X64DriverCheckAEnter.

Print Assumptions ConLeche.X64StoreNumericBytes.X64StoreNumericBytes.paired_aligned
  ConLeche.X64StoreNumericBytes.X64StoreNumericBytes.fixed_step
  ConLeche.X64StoreNumericBytes.X64StoreNumericBytes.paired_prefix_bits
  ConLeche.X64StoreNumericBytes.X64StoreNumericBytes.span_split
  ConLeche.X64StoreNumericBytes.X64StoreNumericBytes.span_first
  ConLeche.X64StoreNumericBytes.X64StoreNumericBytes.numeric_single
  ConLeche.X64StoreNumericBytes.X64StoreNumericBytes.wide_word
  ConLeche.X64StoreNumericBytes.X64StoreNumericBytes.literal_word
  ConLeche.X64StoreNumericBytes.X64StoreNumericBytes.numeric_load
  ConLeche.X64StoreNumericBytes.X64StoreNumericBytes.numeric_write
  ConLeche.X64StoreNumericBytes.X64StoreNumericBytes.load_effect
  ConLeche.X64StoreNumericBytes.X64StoreNumericBytes.paired_store_step
  ConLeche.X64StoreNumericBytes.X64StoreNumericBytes.paired_load
  ConLeche.X64StoreNumericBytes.X64StoreNumericBytes.paired_add_base
  ConLeche.X64StoreNumericRun.X64StoreNumericRun.paired_prefix
  ConLeche.X64StoreNumericRun.X64StoreNumericRun.fixed_memory
  ConLeche.X64StoreNumericRun.X64StoreNumericRun.paired_write
  ConLeche.X64StoreNumericRun.X64StoreNumericRun.paired_group
  ConLeche.X64StoreNumericRun.X64StoreNumericRun.paired_sequence
  ConLeche.X64StoreNumericTail.X64StoreNumericTail.paired_tail_step
  ConLeche.X64StoreNumericTail.X64StoreNumericTail.tail_position
  ConLeche.X64StoreNumericTail.X64StoreNumericTail.numeric_jump
  ConLeche.X64StoreNumericTail.X64StoreNumericTail.paired_tail
  ConLeche.X64StoreNumericImage.X64StoreNumericImage.enter_count
  ConLeche.X64StoreNumericImage.X64StoreNumericImage.checker_span
  ConLeche.X64StoreNumericImage.X64StoreNumericImage.paired_image
  ConLeche.X64StoreNumericImage.X64StoreNumericImage.paired_reader
  ConLeche.X64StoreNumericImage.X64StoreNumericImage.paired_complete
  ConLeche.X64StoreNumericSplit.X64StoreNumericSplit.append_setup_count
  ConLeche.X64StoreNumericSplit.X64StoreNumericSplit.extend_cut
  ConLeche.X64StoreNumericSplit.X64StoreNumericSplit.outside_cut
  ConLeche.X64StoreNumericSplit.X64StoreNumericSplit.guard_cut
  ConLeche.X64StoreNumericSplit.X64StoreNumericSplit.split_stores
  ConLeche.X64StoreNumericSplit.X64StoreNumericSplit.short_stores
  ConLeche.X64ReaderAfterStores.X64ReaderAfterStores.tail_post_drive
  ConLeche.X64ReaderAfterStores.X64ReaderAfterStores.through_stores
  ConLeche.X64ReaderAfterStores.X64ReaderAfterStores.after_stores
  ConLeche.X64ReaderAfterStores.X64ReaderAfterStores.reader_at_enter
  ConLeche.X64DriverCheckAEnter.X64DriverCheckAEnter.mapped_enter.
