(** Strict type-object object success ends within its actual input. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import ScanTypes ScanCursor ScanCursorResult ScanCursorObject ScanCursorIndType AguaLFrontInductiveRuleSourceBounds.
Import ListNotations ScanTypes ScanCursorResult ScanCursorObject AguaLFrontInductiveRuleSourceBounds.
Unset Implicit Arguments.
Module AguaLFrontInductiveTypeSourceBounds.
Theorem type_source_endpoint_bound b start record ending:
 ScanCursorIndType.scanIndType b start=Success record ending->ending<=length b.
Proof.
 rewrite ScanCursorIndType.generic;unfold scanObject;destruct(ScanCursor.byteAt b start=?123);[|discriminate].
 unfold scanLoop;destruct(loopFuel ScanCursorIndType.fields 2046(length b-S start)b(S start)true 0(mkIndTypeRec(mkCVRec 0 [] 0)[] false false false 0 0 0))
 as[result endpoint|tag position]eqn:Loop;cbn[mapResult ScanCursorIndType.finish];intro Parsed;[|discriminate].
 injection Parsed as <- <-;eapply object_loop_endpoint_bound;exact Loop.
Qed.
End AguaLFrontInductiveTypeSourceBounds.
Print Assumptions AguaLFrontInductiveTypeSourceBounds.type_source_endpoint_bound.
