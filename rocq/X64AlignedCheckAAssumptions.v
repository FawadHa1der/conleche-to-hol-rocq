(** One assumption traversal for the whole selection. The report
    must print a closed context before any kernel review. *)
From ConLeche Require Import X64MatchedSegment
  X64EnterNumeric
  X64ModeNumeric
  X64DriverNumericCheckA.

Print Assumptions ConLeche.X64MatchedSegment.X64MatchedSegment.lockstep_aligned
  ConLeche.X64MatchedSegment.X64MatchedSegment.lockstep_drive
  ConLeche.X64MatchedSegment.X64MatchedSegment.advance_point
  ConLeche.X64MatchedSegment.X64MatchedSegment.drive_post
  ConLeche.X64MatchedSegment.X64MatchedSegment.locked_step
  ConLeche.X64MatchedSegment.X64MatchedSegment.stable_read
  ConLeche.X64MatchedSegment.X64MatchedSegment.stable_write
  ConLeche.X64MatchedSegment.X64MatchedSegment.stable_branch
  ConLeche.X64MatchedSegment.X64MatchedSegment.relative_address
  ConLeche.X64EnterNumeric.X64EnterNumeric.enter_step
  ConLeche.X64EnterNumeric.X64EnterNumeric.match_save
  ConLeche.X64EnterNumeric.X64EnterNumeric.match_saves
  ConLeche.X64EnterNumeric.X64EnterNumeric.match_push
  ConLeche.X64EnterNumeric.X64EnterNumeric.match_pushes
  ConLeche.X64EnterNumeric.X64EnterNumeric.match_stack
  ConLeche.X64EnterNumeric.X64EnterNumeric.matched_setup
  ConLeche.X64EnterNumeric.X64EnterNumeric.call_inside
  ConLeche.X64EnterNumeric.X64EnterNumeric.call_step_matched
  ConLeche.X64EnterNumeric.X64EnterNumeric.numeric_below
  ConLeche.X64EnterNumeric.X64EnterNumeric.numeric_call
  ConLeche.X64EnterNumeric.X64EnterNumeric.matched_burn
  ConLeche.X64EnterNumeric.X64EnterNumeric.matched_invoke
  ConLeche.X64EnterNumeric.X64EnterNumeric.matched_call
  ConLeche.X64ModeNumeric.X64ModeNumeric.mode_pair_step
  ConLeche.X64ModeNumeric.X64ModeNumeric.mode_decode_11
  ConLeche.X64ModeNumeric.X64ModeNumeric.mode_decode_29
  ConLeche.X64ModeNumeric.X64ModeNumeric.mode_decode_64
  ConLeche.X64ModeNumeric.X64ModeNumeric.mode_decode_77
  ConLeche.X64ModeNumeric.X64ModeNumeric.mode_decode_87
  ConLeche.X64ModeNumeric.X64ModeNumeric.matched_stack_guard
  ConLeche.X64ModeNumeric.X64ModeNumeric.matched_first_mode
  ConLeche.X64ModeNumeric.X64ModeNumeric.matched_third_mode
  ConLeche.X64ModeNumeric.X64ModeNumeric.matched_check_a_jump
  ConLeche.X64ModeNumeric.X64ModeNumeric.matched_mode_three
  ConLeche.X64DriverNumericCheckA.X64DriverNumericCheckA.check_a_count
  ConLeche.X64DriverNumericCheckA.X64DriverNumericCheckA.to_burn
  ConLeche.X64DriverNumericCheckA.X64DriverNumericCheckA.to_check
  ConLeche.X64DriverNumericCheckA.X64DriverNumericCheckA.to_check_a
  ConLeche.X64DriverNumericCheckA.X64DriverNumericCheckA.continue_reader
  ConLeche.X64DriverNumericCheckA.X64DriverNumericCheckA.reader_check_a
  ConLeche.X64DriverNumericCheckA.X64DriverNumericCheckA.mapped_check_a.
