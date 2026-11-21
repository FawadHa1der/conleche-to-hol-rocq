(** Exact strict block entry initializes three empty typed lists and required mask 26. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import ScanTypes ScanCursor ScanCursorResult ScanCursorObject ScanCursorIndDecl
 AguaLFrontSourceObjectPrefix AguaLFrontInductiveBlockSourceStep.
Import ListNotations ScanTypes ScanCursorResult AguaLFrontSourceObjectPrefix AguaLFrontInductiveBlockSourceStep.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveBlockSourceEntry.
Theorem block_source_entry b start types ctors recs ending:
 ScanCursorIndDecl.scanIndDecl b start=Success(DRInd types ctors recs)ending->start<length b/\
 blockLoop b(S start)true 0([],[],[])=Some((ctors,recs,types),ending).
Proof.
 rewrite ScanCursorIndDecl.generic;unfold ScanCursorObject.scanObject.
 destruct(ScanCursor.byteAt b start=?123)eqn:Brace;[|discriminate].
 assert(Bound:start<length b).
 { destruct(Nat.lt_ge_cases start(length b));[assumption|].
   unfold ScanCursor.byteAt in Brace;rewrite nth_overflow in Brace by assumption;discriminate. }
 unfold blockLoop;destruct(ScanCursorObject.scanLoop ScanCursorIndDecl.fields 26 b(S start)true 0([],[],[]))as[[[cs rs]ts]endpoint|tag position]eqn:Loop;
 cbn[ScanCursorObject.mapResult ScanCursorIndDecl.finish successOnly];intro Parsed;
 [injection Parsed as <- <- <- <-;auto|discriminate].
Qed.
End AguaLFrontInductiveBlockSourceEntry.
Print Assumptions AguaLFrontInductiveBlockSourceEntry.block_source_entry.
