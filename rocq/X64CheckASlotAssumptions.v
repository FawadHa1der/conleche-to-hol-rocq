(** One assumption traversal for the whole selection. The report
    must print a closed context before any kernel review. *)
From ConLeche Require Import X64CheckAOuter
  X64CheckASaved
  X64CheckAPrefix
  X64CheckAPresize
  X64CheckAOrigin
  X64CheckAVector
  X64CheckACalls
  X64CheckAReturned
  X64CheckAPair
  X64DriverCheckASlots.

Print Assumptions ConLeche.X64CheckAOuter.X64CheckAOuter.cells
  ConLeche.X64CheckAOuter.X64CheckAOuter.bytes
  ConLeche.X64CheckAOuter.X64CheckAOuter.below_at
  ConLeche.X64CheckAOuter.X64CheckAOuter.below_word
  ConLeche.X64CheckAOuter.X64CheckAOuter.between
  ConLeche.X64CheckAOuter.X64CheckAOuter.post
  ConLeche.X64CheckAOuter.X64CheckAOuter.returned
  ConLeche.X64CheckASaved.X64CheckASaved.cap_saved
  ConLeche.X64CheckASaved.X64CheckASaved.presize_slots
  ConLeche.X64CheckAPrefix.X64CheckAPrefix.measured_slots
  ConLeche.X64CheckAPresize.X64CheckAPresize.checker_sizes
  ConLeche.X64CheckAPresize.X64CheckAPresize.abi_headers
  ConLeche.X64CheckAPresize.X64CheckAPresize.headers_apart
  ConLeche.X64CheckAPresize.X64CheckAPresize.after_presize
  ConLeche.X64CheckAPresize.X64CheckAPresize.after_intern
  ConLeche.X64CheckAOrigin.X64CheckAOrigin.outer_reader
  ConLeche.X64CheckAOrigin.X64CheckAOrigin.saved_return
  ConLeche.X64CheckAOrigin.X64CheckAOrigin.keep_slots
  ConLeche.X64CheckAOrigin.X64CheckAOrigin.suffix_outer
  ConLeche.X64CheckAVector.X64CheckAVector.reader_outer
  ConLeche.X64CheckAVector.X64CheckAVector.outer_words
  ConLeche.X64CheckAVector.X64CheckAVector.vector_outer
  ConLeche.X64CheckAVector.X64CheckAVector.after_outer_vector
  ConLeche.X64CheckACalls.X64CheckACalls.spill_call
  ConLeche.X64CheckACalls.X64CheckACalls.pair_frame
  ConLeche.X64CheckACalls.X64CheckACalls.list_entry
  ConLeche.X64CheckACalls.X64CheckACalls.guarded_frame
  ConLeche.X64CheckACalls.X64CheckACalls.after_return
  ConLeche.X64CheckACalls.X64CheckACalls.carry_leg
  ConLeche.X64CheckAReturned.X64CheckAReturned.carry_published
  ConLeche.X64CheckAReturned.X64CheckAReturned.carry_sort
  ConLeche.X64CheckAReturned.X64CheckAReturned.carry_succ
  ConLeche.X64CheckAReturned.X64CheckAReturned.carry_zero
  ConLeche.X64CheckAReturned.X64CheckAReturned.resume_slots
  ConLeche.X64CheckAPair.X64CheckAPair.through_list
  ConLeche.X64CheckAPair.X64CheckAPair.through_pair
  ConLeche.X64DriverCheckASlots.X64DriverCheckASlots.through_names
  ConLeche.X64DriverCheckASlots.X64DriverCheckASlots.after_miss
  ConLeche.X64DriverCheckASlots.X64DriverCheckASlots.mapped_reserved.
