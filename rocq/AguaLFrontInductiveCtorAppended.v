(** Complete previously installed source meanings survive later permanent allocation. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontTenSourceState
 AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentGeometry AguaLFrontInductivePermanentWords
 AguaLFrontInductivePermanentAppend AguaLFrontInductivePermanentAppendFields AguaLFrontInductiveCtorMeaning.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontTenSourceState
 AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentGeometry AguaLFrontInductivePermanentWords
 AguaLFrontInductivePermanentAppend AguaLFrontInductivePermanentAppendFields AguaLFrontInductiveCtorMeaning.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveCtorAppended.
Local Opaque U W add.

Theorem permanent_ctor_appended names levels lists graph persistent scratch m final handles nameHandles levelHandles raw q cv params fields:
 TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles raw->
 TenSourceState names levels lists graph persistent scratch final handles nameHandles levelHandles raw->
 PermanentAppended m final->PermanentOwned m q(W 7)->PermanentCtorMeaning levels m q cv params fields->
 PermanentCtorMeaning levels final q cv params fields.
Proof.
 intros Before After Appended Owned[Tag[Cv[Params Fields]]].
 assert(Cell:forall index,(index<7)%nat->readWord final(tier0 68)(permanentAddress q index)=readWord m(tier0 68)(permanentAddress q index)).
 { intros index Bound;apply(permanent_appended_word _ _ _ _ _ Appended Owned);change(Z.of_nat index<7);lia. }
 unfold PermanentCtorMeaning;split.
 - pose proof(Cell 0%nat ltac:(lia))as Same;change(readWord final(tier0 68)q=readWord m(tier0 68)q)in Same;rewrite Same;exact Tag.
 - split.
   + eapply permanent_cv_appended;[exact Before|exact After|exact Appended| |exact Cv].
     apply permanent_subblock with(base:=q)(size:=W 7);[exact Owned|change(1<7);lia|change(1+4<=7);lia].
   + split;[pose proof(Cell 5%nat ltac:(lia))as Same;change(readWord final(tier0 68)(add q(W 5))=readWord m(tier0 68)(add q(W 5)))in Same;rewrite Same;exact Params|pose proof(Cell 6%nat ltac:(lia))as Same;change(readWord final(tier0 68)(add q(W 6))=readWord m(tier0 68)(add q(W 6)))in Same;rewrite Same;exact Fields].
Qed.

End AguaLFrontInductiveCtorAppended.
Print Assumptions AguaLFrontInductiveCtorAppended.permanent_ctor_appended.
