(** One assumption traversal for the whole selection. The report
    must print a closed context before any kernel review. *)
From ConLeche Require Import X64RomReturnStart
  X64RomReturnOrigin
  X64RomReturnVector
  X64RomReturnPair
  X64DriverReservedReturn.

Print Assumptions ConLeche.X64RomReturnStart.X64RomReturnStart.all_both
  ConLeche.X64RomReturnStart.X64RomReturnStart.guard_join
  ConLeche.X64RomReturnStart.X64RomReturnStart.tail_join
  ConLeche.X64RomReturnStart.X64RomReturnStart.prologue_join
  ConLeche.X64RomReturnStart.X64RomReturnStart.call_join
  ConLeche.X64RomReturnStart.X64RomReturnStart.mode_join
  ConLeche.X64RomReturnStart.X64RomReturnStart.cap_join
  ConLeche.X64RomReturnStart.X64RomReturnStart.body_join
  ConLeche.X64RomReturnStart.X64RomReturnStart.pin_join
  ConLeche.X64RomReturnStart.X64RomReturnStart.reaches_both
  ConLeche.X64RomReturnStart.X64RomReturnStart.measured
  ConLeche.X64RomReturnOrigin.X64RomReturnOrigin.saved_pc_address
  ConLeche.X64RomReturnOrigin.X64RomReturnOrigin.at_intern_word
  ConLeche.X64RomReturnOrigin.X64RomReturnOrigin.word_bytes
  ConLeche.X64RomReturnOrigin.X64RomReturnOrigin.as_name_return
  ConLeche.X64RomReturnOrigin.X64RomReturnOrigin.through_reader
  ConLeche.X64RomReturnOrigin.X64RomReturnOrigin.saved_origin
  ConLeche.X64RomReturnOrigin.X64RomReturnOrigin.keep_return
  ConLeche.X64RomReturnOrigin.X64RomReturnOrigin.suffix_return
  ConLeche.X64RomReturnVector.X64RomReturnVector.reader_return_word
  ConLeche.X64RomReturnVector.X64RomReturnVector.suffix_words
  ConLeche.X64RomReturnVector.X64RomReturnVector.vector_above
  ConLeche.X64RomReturnVector.X64RomReturnVector.replay_store
  ConLeche.X64RomReturnVector.X64RomReturnVector.replay_jump
  ConLeche.X64RomReturnVector.X64RomReturnVector.after_vector
  ConLeche.X64RomReturnPair.X64RomReturnPair.restored_fifth
  ConLeche.X64RomReturnPair.X64RomReturnPair.first_saved
  ConLeche.X64RomReturnPair.X64RomReturnPair.second_saved
  ConLeche.X64RomReturnPair.X64RomReturnPair.through_list
  ConLeche.X64RomReturnPair.X64RomReturnPair.through_pair
  ConLeche.X64DriverReservedReturn.X64DriverReservedReturn.through_names
  ConLeche.X64DriverReservedReturn.X64DriverReservedReturn.after_miss
  ConLeche.X64DriverReservedReturn.X64DriverReservedReturn.mapped_reserved.
