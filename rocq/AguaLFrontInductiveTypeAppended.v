(** Complete previously installed source meanings survive later permanent allocation. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontTenSourceState
 AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentGeometry AguaLFrontInductivePermanentWords
 AguaLFrontInductivePermanentAppend AguaLFrontInductivePermanentAppendFields AguaLFrontInductiveTypeTail AguaLFrontInductiveCapsLayout.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontTenSourceState
 AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentGeometry AguaLFrontInductivePermanentWords
 AguaLFrontInductivePermanentAppend AguaLFrontInductivePermanentAppendFields AguaLFrontInductiveTypeTail AguaLFrontInductiveCapsLayout.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveTypeAppended.
Local Opaque U W add.

Theorem permanent_type_appended names levels lists graph persistent scratch m final handles nameHandles levelHandles raw q cv:
 TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles raw->
 TenSourceState names levels lists graph persistent scratch final handles nameHandles levelHandles raw->
 PermanentAppended m final->PermanentOwned m q(W 20)->PermanentTypeMeaning levels m q cv->
 PermanentTypeMeaning levels final q cv.
Proof.
 intros Before After Appended Owned[Tag[Cv Caps]].
 unfold PermanentTypeMeaning;split.
 - pose proof(permanent_appended_word _ _ _ _ 0 Appended Owned ltac:(change(0<20);lia))as Same.
   change(readWord final(tier0 68)q=readWord m(tier0 68)q)in Same;rewrite Same;exact Tag.
 - split.
   + eapply permanent_cv_appended;[exact Before|exact After|exact Appended| |exact Cv].
     apply permanent_subblock with(base:=q)(size:=W 20);[exact Owned|change(1<20);lia|change(1+4<=20);lia].
   + assert(CapsOwned:PermanentOwned m(add q(W 5))(W 15)).
     { apply permanent_subblock with(base:=q)(size:=W 20);[exact Owned|change(5<20);lia|change(5+15<=20);lia]. }
     intros index Bound;rewrite(permanent_appended_word _ _ _ _ index Appended CapsOwned ltac:(change(Z.of_nat index<15);lia));apply Caps;exact Bound.
Qed.

End AguaLFrontInductiveTypeAppended.
Print Assumptions AguaLFrontInductiveTypeAppended.permanent_type_appended.
