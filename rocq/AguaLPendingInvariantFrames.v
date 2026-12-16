(** Reset and hoist effects preserve the worker's shared graph state.
    Neither operation changes the open/closed flags. *)
From Stdlib Require Import micromega.Lia.
From ConLeche Require Import AguaL AguaLArenaNameLevelInvariant
  AguaLInvariantFrames AguaLIwReset AguaLIwResetGraph AguaLHoistFrame.
Import AguaL AguaLArenaNameLevelInvariant AguaLInvariantFrames
  AguaLIwReset AguaLHoistFrame.
Unset Implicit Arguments.
Module AguaLPendingInvariantFrames.

Theorem reset names levels m:
 NameLevelInvariant names levels m->NameLevelInvariant names levels(iwResetMemory m).
Proof.
 intro Before;apply(invariant_read_frame names levels m(iwResetMemory m)).
 - intro c;apply AguaLIwResetGraph.constructor_reads.
 - apply AguaLIwResetGraph.arrays;discriminate.
 - apply AguaLIwResetGraph.arrays;discriminate.
 - intro t;apply AguaLIwResetGraph.arrays;intro Same;apply(f_equal arr)in Same;discriminate.
 - intro t;apply AguaLIwResetGraph.arrays;intro Same;apply(f_equal arr)in Same;discriminate.
 - intro t;apply AguaLIwResetGraph.arrays;intro Same;apply(f_equal arr)in Same;discriminate.
 - exact Before.
Qed.

Theorem hoist names levels m final:HoistFrame m final->NameLevelInvariant names levels m->NameLevelInvariant names levels final.
Proof.
 intros Frame State;eapply(invariant_read_frame names levels m final).
 - intro c;apply AguaLHoistFrame.store;exact Frame.
 - apply(hoist_frame_arrays _ _ Frame);[cbn[arr tier0];lia|discriminate].
 - apply(hoist_frame_arrays _ _ Frame);[cbn[arr tier0];lia|discriminate].
 - intro t;apply(hoist_frame_arrays _ _ Frame);[cbn[arr tierA];lia|intro Same;apply(f_equal arr)in Same;discriminate].
 - intro t;apply(hoist_frame_arrays _ _ Frame);[cbn[arr tierA];lia|intro Same;apply(f_equal arr)in Same;discriminate].
 - intro t;apply(hoist_frame_arrays _ _ Frame);[cbn[arr tierA];lia|intro Same;apply(f_equal arr)in Same;discriminate].
 - exact State.
Qed.

End AguaLPendingInvariantFrames.
Print Assumptions AguaLPendingInvariantFrames.reset AguaLPendingInvariantFrames.hoist.
