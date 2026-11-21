(** The strict source constructor-object-list entry supplies the initialized empty list
    state and a real opening bracket for the original ind_list simulation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import ScanTypes ScanCursor ScanCursorResult ScanCursorList ScanCursorIndCtorList
 AguaLFrontSourceObjectPrefix AguaLFrontInductiveCtorListSource.
Import ListNotations ScanTypes ScanCursorResult AguaLFrontSourceObjectPrefix AguaLFrontInductiveCtorListSource.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveCtorListSourceEntry.
Theorem ctor_list_source_entry b start records ending:
 ScanCursorIndCtorList.scanIndCtors b start=Success records ending->start<length b/\
 ctorListLoop b(S start)[]true=Some(records,ending).
Proof.
 unfold ScanCursorIndCtorList.scanIndCtors;destruct(ScanCursor.byteAt b start=?91)eqn:Bracket;[|discriminate].
 assert(Inside:start<length b).
 { destruct(Nat.lt_ge_cases start(length b));[assumption|].
   unfold ScanCursor.byteAt in Bracket;rewrite nth_overflow in Bracket by assumption;discriminate. }
 unfold ScanCursorIndCtorList.scanIndCtorListLoop;rewrite ScanCursorIndCtorList.loop_spec.
 intro Parsed;split;[exact Inside|unfold ctorListLoop,ScanCursorList.scanListLoop;rewrite Parsed;reflexivity].
Qed.
End AguaLFrontInductiveCtorListSourceEntry.
Print Assumptions AguaLFrontInductiveCtorListSourceEntry.ctor_list_source_entry.
