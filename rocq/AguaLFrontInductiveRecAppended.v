(** Complete previously installed source meanings survive later permanent allocation. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontTenSourceState
 AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentGeometry AguaLFrontInductivePermanentWords
 AguaLFrontInductivePermanentAppend AguaLFrontInductivePermanentAppendFields AguaLFrontInductiveRecMeaning AguaLFrontInductivePermanentRuleVector AguaLFrontInductivePermanentRulesAppended.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontTenSourceState
 AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentGeometry AguaLFrontInductivePermanentWords
 AguaLFrontInductivePermanentAppend AguaLFrontInductivePermanentAppendFields AguaLFrontInductiveRecMeaning AguaLFrontInductivePermanentRuleVector AguaLFrontInductivePermanentRulesAppended.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRecAppended.
Local Opaque U W add.

Theorem permanent_rec_appended names levels lists graph persistent scratch m final handles nameHandles levelHandles raw q cv major minor rules:
 TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles raw->
 TenSourceState names levels lists graph persistent scratch final handles nameHandles levelHandles raw->
 PermanentAppended m final->PermanentOwned m q(W 9)->PermanentRecMeaning levels m q cv major minor rules->
 PermanentRecMeaning levels final q cv major minor rules.
Proof.
 intros Before After Appended Owned[Tag[Cv[Major[Minor(base&count&Base&Count&Length&Rules)]]]].
 assert(Cell:forall index,(index<9)%nat->readWord final(tier0 68)(permanentAddress q index)=readWord m(tier0 68)(permanentAddress q index)).
 { intros index Bound;apply(permanent_appended_word _ _ _ _ _ Appended Owned);change(Z.of_nat index<9);lia. }
 unfold PermanentRecMeaning;split.
 - pose proof(Cell 0%nat ltac:(lia))as Same;change(readWord final(tier0 68)q=readWord m(tier0 68)q)in Same;rewrite Same;exact Tag.
 - split.
   + eapply permanent_cv_appended;[exact Before|exact After|exact Appended| |exact Cv].
     apply permanent_subblock with(base:=q)(size:=W 9);[exact Owned|change(1<9);lia|change(1+4<=9);lia].
   + split;[pose proof(Cell 5%nat ltac:(lia))as Same;change(readWord final(tier0 68)(add q(W 5))=readWord m(tier0 68)(add q(W 5)))in Same;rewrite Same;exact Major|split;[pose proof(Cell 6%nat ltac:(lia))as Same;change(readWord final(tier0 68)(add q(W 6))=readWord m(tier0 68)(add q(W 6)))in Same;rewrite Same;exact Minor|]].
     exists base,count;split;[pose proof(Cell 7%nat ltac:(lia))as Same;change(readWord final(tier0 68)(add q(W 7))=readWord m(tier0 68)(add q(W 7)))in Same;rewrite Same;exact Base|split;[pose proof(Cell 8%nat ltac:(lia))as Same;change(readWord final(tier0 68)(add q(W 8))=readWord m(tier0 68)(add q(W 8)))in Same;rewrite Same;exact Count|split;[exact Length|]]].
     exact(permanent_rules_appended names levels lists graph persistent scratch _ _ handles nameHandles levelHandles raw _ _ Before After Appended Rules).
Qed.

End AguaLFrontInductiveRecAppended.
Print Assumptions AguaLFrontInductiveRecAppended.permanent_rec_appended.
