(** String allocation preserves both complete frontend ID stores; it changes
    CTL[0], while their dense counters and memo stamps are disjoint. *)
From ConLeche Require Import X64Words AguaL AguaLArenaMemoLayout AguaLArenaProtectedMemos
  AguaLFrontTableFrame AguaLFrontAllTableFrame AguaLFrontStringWriteFrame.
Import X64Words AguaL AguaLArenaMemoLayout AguaLArenaProtectedMemos
  AguaLFrontTableFrame AguaLFrontAllTableFrame AguaLFrontStringWriteFrame.
Unset Implicit Arguments.
Module AguaLFrontStringIdFrame.
Theorem string_front_tables_frame before after : StringWriteFrame before after -> FrontTablesFrame before after.
Proof.
  intro Frame;split;constructor.
  - apply(string_frame_arrays _ _ Frame);discriminate.
  - apply(string_frame_control _ _ Frame);discriminate.
  - split;[apply(string_frame_arrays _ _ Frame);discriminate|].
    split;[apply(string_frame_control _ _ Frame);discriminate|apply(string_frame_sizes _ _ Frame)].
  - apply(string_frame_arrays _ _ Frame);discriminate.
  - apply(string_frame_control _ _ Frame);discriminate.
  - split;[apply(string_frame_arrays _ _ Frame);discriminate|].
    split;[apply(string_frame_control _ _ Frame);discriminate|apply(string_frame_sizes _ _ Frame)].
Qed.
Print Assumptions string_front_tables_frame.
End AguaLFrontStringIdFrame.
