(** The strict source recursor-list entry supplies the initialized empty list
    state and a real opening bracket for the original ind_list simulation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import ScanTypes ScanCursor ScanCursorResult ScanCursorList ScanCursorIndRecList
 AguaLFrontSourceObjectPrefix AguaLFrontInductiveRecListSource.
Import ListNotations ScanTypes ScanCursorResult AguaLFrontSourceObjectPrefix AguaLFrontInductiveRecListSource.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRecListSourceEntry.
Theorem rec_list_source_entry b start records ending:
 ScanCursorIndRecList.scanIndRecs b start=Success records ending->start<length b/\
 recListLoop b(S start)[]true=Some(records,ending).
Proof.
 unfold ScanCursorIndRecList.scanIndRecs;destruct(ScanCursor.byteAt b start=?91)eqn:Bracket;[|discriminate].
 assert(Inside:start<length b).
 { destruct(Nat.lt_ge_cases start(length b));[assumption|].
   unfold ScanCursor.byteAt in Bracket;rewrite nth_overflow in Bracket by assumption;discriminate. }
 unfold ScanCursorIndRecList.scanIndRecListLoop;rewrite ScanCursorIndRecList.loop_spec.
 intro Parsed;split;[exact Inside|unfold recListLoop,ScanCursorList.scanListLoop;rewrite Parsed;reflexivity].
Qed.
End AguaLFrontInductiveRecListSourceEntry.
Print Assumptions AguaLFrontInductiveRecListSourceEntry.rec_list_source_entry.
