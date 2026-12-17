(** One assumption traversal for the whole selection. The report
    must print a closed context before any kernel review. *)
From ConLeche Require Import X64FrontCallBytes
  X64FrontCallFrame
  X64FrontCall
  X64FrontRun
  AguaLCheckLoadedFront
  X64DriverFrontPair.

Print Assumptions ConLeche.X64FrontCallBytes.X64FrontCallBytes.after_intern_address
  ConLeche.X64FrontCallBytes.X64FrontCallBytes.after_builtin_address
  ConLeche.X64FrontCallBytes.X64FrontCallBytes.after_front_address
  ConLeche.X64FrontCallBytes.X64FrontCallBytes.after_prepare_address
  ConLeche.X64FrontCallBytes.X64FrontCallBytes.after_all_pins_address
  ConLeche.X64FrontCallBytes.X64FrontCallBytes.check_a_chunk
  ConLeche.X64FrontCallBytes.X64FrontCallBytes.check_a_slice
  ConLeche.X64FrontCallBytes.X64FrontCallBytes.builtin_piece
  ConLeche.X64FrontCallBytes.X64FrontCallBytes.builtin_slice
  ConLeche.X64FrontCallBytes.X64FrontCallBytes.builtin_rows
  ConLeche.X64FrontCallBytes.X64FrontCallBytes.front_piece
  ConLeche.X64FrontCallBytes.X64FrontCallBytes.front_slice
  ConLeche.X64FrontCallBytes.X64FrontCallBytes.front_rows
  ConLeche.X64FrontCallBytes.X64FrontCallBytes.allPins_piece
  ConLeche.X64FrontCallBytes.X64FrontCallBytes.allPins_slice
  ConLeche.X64FrontCallBytes.X64FrontCallBytes.allPins_rows
  ConLeche.X64FrontCallFrame.X64FrontCallFrame.published_caller
  ConLeche.X64FrontCallFrame.X64FrontCallFrame.check_frame
  ConLeche.X64FrontCallFrame.X64FrontCallFrame.counter_test
  ConLeche.X64FrontCallFrame.X64FrontCallFrame.nullary_entry
  ConLeche.X64FrontCallFrame.X64FrontCallFrame.other_local
  ConLeche.X64FrontCallFrame.X64FrontCallFrame.restore_local
  ConLeche.X64FrontCallFrame.X64FrontCallFrame.restore_caller
  ConLeche.X64FrontCall.X64FrontCall.three_steps
  ConLeche.X64FrontCall.X64FrontCall.four_steps
  ConLeche.X64FrontCall.X64FrontCall.counter_zero
  ConLeche.X64FrontCall.X64FrontCall.nullary_transfer
  ConLeche.X64FrontRun.X64FrontRun.builtin_binding
  ConLeche.X64FrontRun.X64FrontRun.front_binding
  ConLeche.X64FrontRun.X64FrontRun.all_pins_binding
  ConLeche.X64FrontRun.X64FrontRun.front_space
  ConLeche.X64FrontRun.X64FrontRun.run_nullary
  ConLeche.X64FrontRun.X64FrontRun.returned_at
  ConLeche.X64FrontRun.X64FrontRun.front_cases
  ConLeche.AguaLCheckLoadedFront.AguaLCheckLoadedFront.actual_frontend
  ConLeche.AguaLCheckLoadedFront.AguaLCheckLoadedFront.install_tail
  ConLeche.AguaLCheckLoadedFront.AguaLCheckLoadedFront.nullary_step
  ConLeche.AguaLCheckLoadedFront.AguaLCheckLoadedFront.after_accept_calls
  ConLeche.AguaLCheckLoadedFront.AguaLCheckLoadedFront.front_test
  ConLeche.AguaLCheckLoadedFront.AguaLCheckLoadedFront.run_frontend
  ConLeche.AguaLCheckLoadedFront.AguaLCheckLoadedFront.walk_frontend
  ConLeche.AguaLCheckLoadedFront.AguaLCheckLoadedFront.published_frontend
  ConLeche.X64DriverFrontPair.X64DriverFrontPair.source_stop
  ConLeche.X64DriverFrontPair.X64DriverFrontPair.execute_leg
  ConLeche.X64DriverFrontPair.X64DriverFrontPair.after_published
  ConLeche.X64DriverFrontPair.X64DriverFrontPair.continue_returned.
