(** Strict recursor object success ends within its actual input. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import ScanTypes ScanCursor ScanCursorResult ScanCursorObject ScanCursorIndRec AguaLFrontInductiveRuleSourceBounds.
Import ListNotations ScanTypes ScanCursorResult ScanCursorObject AguaLFrontInductiveRuleSourceBounds.
Unset Implicit Arguments.
Module AguaLFrontInductiveRecSourceBounds.
Theorem rec_source_endpoint_bound b start record ending:
 ScanCursorIndRec.scanIndRec b start=Success record ending->ending<=length b.
Proof.
 rewrite ScanCursorIndRec.generic;unfold scanObject;destruct(ScanCursor.byteAt b start=?123);[|discriminate].
 unfold scanLoop;destruct(loopFuel ScanCursorIndRec.fields 2046(length b-S start)b(S start)true 0(mkIndRecRec(mkCVRec 0 [] 0)false false 0 0 0 0 []))
 as[result endpoint|tag position]eqn:Loop;cbn[mapResult ScanCursorIndRec.finish];intro Parsed;[|discriminate].
 injection Parsed as <- <-;eapply object_loop_endpoint_bound;exact Loop.
Qed.
End AguaLFrontInductiveRecSourceBounds.
Print Assumptions AguaLFrontInductiveRecSourceBounds.rec_source_endpoint_bound.
