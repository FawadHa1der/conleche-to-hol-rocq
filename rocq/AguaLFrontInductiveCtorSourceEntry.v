(** Exact strict constructor entry initializes all source metadata and the
    actual required mask 252, allowing cidx and induct to be absent. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import ScanTypes ScanCursor ScanCursorResult ScanCursorObject ScanCursorIndCtor
 AguaLFrontSourceObjectPrefix AguaLFrontInductiveCtorSourceStep.
Import ListNotations ScanTypes ScanCursorResult AguaLFrontSourceObjectPrefix AguaLFrontInductiveCtorSourceStep.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveCtorSourceEntry.
Definition initialCtor:=mkIndCtorRec(mkCVRec 0 [] 0)false 0 0 None None.
Theorem ctor_source_entry b start result ending:
 ScanCursorIndCtor.scanIndCtor b start=Success result ending->start<length b/\
 ctorLoop b(S start)true 0 initialCtor=Some(result,ending).
Proof.
 rewrite ScanCursorIndCtor.generic;unfold ScanCursorObject.scanObject.
 destruct(ScanCursor.byteAt b start=?123)eqn:Brace;[|discriminate].
 assert(Bound:start<length b).
 { destruct(Nat.lt_ge_cases start(length b));[assumption|].
   unfold ScanCursor.byteAt in Brace;rewrite nth_overflow in Brace by assumption;discriminate. }
 unfold ctorLoop,initialCtor;destruct(ScanCursorObject.scanLoop ScanCursorIndCtor.fields 252 b(S start)true 0
 (mkIndCtorRec(mkCVRec 0 [] 0)false 0 0 None None))as[record endpoint|tag position]eqn:Loop;
 cbn[ScanCursorObject.mapResult ScanCursorIndCtor.finish successOnly];intro Parsed;[injection Parsed as <- <-;auto|discriminate].
Qed.
End AguaLFrontInductiveCtorSourceEntry.
Print Assumptions AguaLFrontInductiveCtorSourceEntry.ctor_source_entry.
