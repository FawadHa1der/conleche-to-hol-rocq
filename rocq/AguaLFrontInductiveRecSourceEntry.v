(** Exact strict recursor entry initializes all source metadata and the
    actual required mask 2046, allowing the ignored all field to be absent. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import ScanTypes ScanCursor ScanCursorResult ScanCursorObject ScanCursorIndRec
 AguaLFrontSourceObjectPrefix AguaLFrontInductiveRecSourceStep.
Import ListNotations ScanTypes ScanCursorResult AguaLFrontSourceObjectPrefix AguaLFrontInductiveRecSourceStep.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRecSourceEntry.
Definition initialRec:=mkIndRecRec(mkCVRec 0 [] 0)false false 0 0 0 0 [].
Theorem rec_source_entry b start result ending:
 ScanCursorIndRec.scanIndRec b start=Success result ending->start<length b/\
 recLoop b(S start)true 0 initialRec=Some(result,ending).
Proof.
 rewrite ScanCursorIndRec.generic;unfold ScanCursorObject.scanObject.
 destruct(ScanCursor.byteAt b start=?123)eqn:Brace;[|discriminate].
 assert(Bound:start<length b).
 { destruct(Nat.lt_ge_cases start(length b));[assumption|].
   unfold ScanCursor.byteAt in Brace;rewrite nth_overflow in Brace by assumption;discriminate. }
 unfold recLoop,initialRec;destruct(ScanCursorObject.scanLoop ScanCursorIndRec.fields 2046 b(S start)true 0
 (mkIndRecRec(mkCVRec 0 [] 0)false false 0 0 0 0 []))as[record endpoint|tag position]eqn:Loop;
 cbn[ScanCursorObject.mapResult ScanCursorIndRec.finish successOnly];intro Parsed;[injection Parsed as <- <-;auto|discriminate].
Qed.
End AguaLFrontInductiveRecSourceEntry.
Print Assumptions AguaLFrontInductiveRecSourceEntry.rec_source_entry.
