(** The strict source type-object-list entry supplies the initialized empty list
    state and a real opening bracket for the original ind_list simulation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import ScanTypes ScanCursor ScanCursorResult ScanCursorList ScanCursorIndTypeList
 AguaLFrontSourceObjectPrefix AguaLFrontInductiveTypeListSource.
Import ListNotations ScanTypes ScanCursorResult AguaLFrontSourceObjectPrefix AguaLFrontInductiveTypeListSource.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveTypeListSourceEntry.
Theorem type_list_source_entry b start records ending:
 ScanCursorIndTypeList.scanIndTypes b start=Success records ending->start<length b/\
 typeListLoop b(S start)[]true=Some(records,ending).
Proof.
 unfold ScanCursorIndTypeList.scanIndTypes;destruct(ScanCursor.byteAt b start=?91)eqn:Bracket;[|discriminate].
 assert(Inside:start<length b).
 { destruct(Nat.lt_ge_cases start(length b));[assumption|].
   unfold ScanCursor.byteAt in Bracket;rewrite nth_overflow in Bracket by assumption;discriminate. }
 unfold ScanCursorIndTypeList.scanIndTypeListLoop;rewrite ScanCursorIndTypeList.loop_spec.
 intro Parsed;split;[exact Inside|unfold typeListLoop,ScanCursorList.scanListLoop;rewrite Parsed;reflexivity].
Qed.
End AguaLFrontInductiveTypeListSourceEntry.
Print Assumptions AguaLFrontInductiveTypeListSourceEntry.type_list_source_entry.
