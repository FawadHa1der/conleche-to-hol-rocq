(** Exact strict type-object entry initializes all source metadata and the
    actual required mask 2046, allowing the ignored all field to be absent. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import ScanTypes ScanCursor ScanCursorResult ScanCursorObject ScanCursorIndType
 AguaLFrontSourceObjectPrefix AguaLFrontInductiveTypeSourceStep.
Import ListNotations ScanTypes ScanCursorResult AguaLFrontSourceObjectPrefix AguaLFrontInductiveTypeSourceStep.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveTypeSourceEntry.
Definition initialType:=mkIndTypeRec(mkCVRec 0 [] 0)[] false false false 0 0 0.
Theorem type_source_entry b start result ending:
 ScanCursorIndType.scanIndType b start=Success result ending->start<length b/\
 typeLoop b(S start)true 0 initialType=Some(result,ending).
Proof.
 rewrite ScanCursorIndType.generic;unfold ScanCursorObject.scanObject.
 destruct(ScanCursor.byteAt b start=?123)eqn:Brace;[|discriminate].
 assert(Bound:start<length b).
 { destruct(Nat.lt_ge_cases start(length b));[assumption|].
   unfold ScanCursor.byteAt in Brace;rewrite nth_overflow in Brace by assumption;discriminate. }
 unfold typeLoop,initialType;destruct(ScanCursorObject.scanLoop ScanCursorIndType.fields 2046 b(S start)true 0
 (mkIndTypeRec(mkCVRec 0 [] 0)[] false false false 0 0 0))as[record endpoint|tag position]eqn:Loop;
 cbn[ScanCursorObject.mapResult ScanCursorIndType.finish successOnly];intro Parsed;[injection Parsed as <- <-;auto|discriminate].
Qed.
End AguaLFrontInductiveTypeSourceEntry.
Print Assumptions AguaLFrontInductiveTypeSourceEntry.type_source_entry.
