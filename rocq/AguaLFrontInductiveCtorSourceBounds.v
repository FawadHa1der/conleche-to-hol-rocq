(** Strict constructor object success ends within its actual input. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import ScanTypes ScanCursor ScanCursorResult ScanCursorObject ScanCursorIndCtor AguaLFrontInductiveRuleSourceBounds.
Import ListNotations ScanTypes ScanCursorResult ScanCursorObject AguaLFrontInductiveRuleSourceBounds.
Unset Implicit Arguments.
Module AguaLFrontInductiveCtorSourceBounds.
Theorem ctor_source_endpoint_bound b start record ending:
 ScanCursorIndCtor.scanIndCtor b start=Success record ending->ending<=length b.
Proof.
 rewrite ScanCursorIndCtor.generic;unfold scanObject;destruct(ScanCursor.byteAt b start=?123);[|discriminate].
 unfold scanLoop;destruct(loopFuel ScanCursorIndCtor.fields 252(length b-S start)b(S start)true 0(mkIndCtorRec(mkCVRec 0 [] 0)false 0 0 None None))
 as[result endpoint|tag position]eqn:Loop;cbn[mapResult ScanCursorIndCtor.finish];intro Parsed;[|discriminate].
 injection Parsed as <- <-;eapply object_loop_endpoint_bound;exact Loop.
Qed.
End AguaLFrontInductiveCtorSourceBounds.
Print Assumptions AguaLFrontInductiveCtorSourceBounds.ctor_source_endpoint_bound.
