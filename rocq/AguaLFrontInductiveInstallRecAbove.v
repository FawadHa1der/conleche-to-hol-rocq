(** A recursor retains its complete CV and rule vector when an older block
    pointer table changes. The source allocator proves both reachable ranges. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontTenSourceState
 AguaLFrontInductiveWorkBlock AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentGeometry AguaLFrontInductivePermanentWords
 AguaLFrontInductivePermanentExtension AguaLFrontInductivePermanentRuleVector AguaLFrontInductivePermanentRuleFrame AguaLFrontInductiveRulesGeometry
 AguaLFrontInductiveInstallAbove AguaLFrontInductiveRecMeaning.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontTenSourceState
 AguaLFrontInductiveWorkBlock AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentGeometry AguaLFrontInductivePermanentWords
 AguaLFrontInductivePermanentExtension AguaLFrontInductivePermanentRuleVector AguaLFrontInductivePermanentRuleFrame AguaLFrontInductiveRulesGeometry
 AguaLFrontInductiveInstallAbove AguaLFrontInductiveRecMeaning.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveInstallRecAbove.
Definition PermanentRecAbove m q lower:=PermanentCvAbove m(add q(W 1))lower/\
 forall base count,readWord m(tier0 68)(add q(W 7))=base->readWord m(tier0 68)(add q(W 8))=count->
 U count<4294967296/\PermanentOwned m base(mul(W 11)count)/\lower<=U base.
Local Opaque U W add mul.
Theorem permanent_rules_extended_above names levels lists graph persistent scratch m final handles nameHandles levelHandles raw destination size base count rules:
 TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles raw->
 TenSourceState names levels lists graph persistent scratch final handles nameHandles levelHandles raw->
 PermanentExtension m final destination size->U count<4294967296->U count=Z.of_nat(List.length rules)->
 PermanentOwned m base(mul(W 11)count)->U destination+U size<=U base->PermanentRuleVector levels m base rules->
 PermanentRuleVector levels final base rules.
Proof.
 intros Before After Extension CountBound Count Owned Beyond Rules index rule Found.
 assert(Inside:(index<List.length rules)%nat)by(apply nth_error_Some;rewrite Found;discriminate).
 assert(IndexWord:U(W(Z.of_nat index))=Z.of_nat index).
 { rewrite U_W,Z.mod_small;[reflexivity|pose proof(U_range count);lia]. }
 destruct(rule_subrecord m base count(W(Z.of_nat index))CountBound Owned ltac:(rewrite IndexWord,Count;lia))as[Block[Address Pointer]].
 rewrite IndexWord,Nat2Z.id in Pointer;rewrite Pointer,IndexWord in Address.
 destruct(Rules index rule Found)as[RuleOwned Meaning];split.
 - eapply permanent_owned_growth;[exact RuleOwned|exact(proj1(permanent_extended_owned _ _ _ _ Extension))|exact(permanent_extended_growth _ _ _ _ Extension)].
 - eapply permanent_rule_meaning_frame;[exact Before|exact After|exact Meaning|].
   intros offset Bound;rewrite permanent_address_add.
   apply(permanent_extension_above_cell _ _ _ _ _ _ _ Extension RuleOwned);[rewrite Address;lia|].
   rewrite(permanent_offset_unsigned(W 11)offset);change(U(W 11))with 11;lia.
Qed.
Theorem permanent_rec_extended_above names levels lists graph persistent scratch m final handles nameHandles levelHandles raw destination size q cv major minor rules:
 TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles raw->
 TenSourceState names levels lists graph persistent scratch final handles nameHandles levelHandles raw->
 PermanentExtension m final destination size->PermanentOwned m q(W 9)->U destination+U size<=U q->
 PermanentRecAbove m q(U destination+U size)->PermanentRecMeaning levels m q cv major minor rules->
 PermanentRecMeaning levels final q cv major minor rules/\PermanentRecAbove final q(U destination+U size).
Proof.
 intros Before After Extension Owned Beyond[Above RuleRanges][Tag[Cv[Major[Minor(base&count&Base&Count&Length&Rules)]]]].
 assert(Cell:forall index,(index<9)%nat->readWord final(tier0 68)(add q(W(Z.of_nat index)))=readWord m(tier0 68)(add q(W(Z.of_nat index)))).
 { intros index Bound;apply(permanent_extension_above_cell _ _ _ _ _ _ _ Extension Owned Beyond).
   rewrite(permanent_offset_unsigned(W 9)index);change(U(W 9))with 9;lia. }
 assert(CvOwned:PermanentOwned m(add q(W 1))(W 4)).
 { apply permanent_subblock with(base:=q)(size:=W 9);[exact Owned|change(1<9);lia|change(1+4<=9);lia]. }
 assert(CvBeyond:U destination+U size<=U(add q(W 1))).
 { rewrite(proj1(work_block_address m 68 q(W 9)(W 1)(proj1 Owned)(proj2 Owned)ltac:(change(1<9);lia)));change(U(W 1))with 1;lia. }
 destruct(RuleRanges base count Base Count)as[CountBound[RuleOwned RuleBeyond]].
 split.
 - split.
   + pose proof(Cell 0%nat ltac:(lia))as Same;rewrite add_zero in Same;rewrite Same;exact Tag.
   + split.
     * exact(permanent_cv_extended_above names levels lists graph persistent scratch _ _ handles nameHandles levelHandles raw destination size(add q(W 1))cv Before After Extension CvOwned CvBeyond Above Cv).
     * split.
       -- pose proof(Cell 5%nat ltac:(lia))as Same;change(readWord final(tier0 68)(add q(W 5))=readWord m(tier0 68)(add q(W 5)))in Same;rewrite Same;exact Major.
       -- split;[pose proof(Cell 6%nat ltac:(lia))as Same6;change(readWord final(tier0 68)(add q(W 6))=readWord m(tier0 68)(add q(W 6)))in Same6;rewrite Same6;exact Minor|].
       exists base,count;split;[pose proof(Cell 7%nat ltac:(lia))as Same7;change(readWord final(tier0 68)(add q(W 7))=readWord m(tier0 68)(add q(W 7)))in Same7;rewrite Same7;exact Base|split;[pose proof(Cell 8%nat ltac:(lia))as Same8;change(readWord final(tier0 68)(add q(W 8))=readWord m(tier0 68)(add q(W 8)))in Same8;rewrite Same8;exact Count|split;[exact Length|]]].
       exact(permanent_rules_extended_above names levels lists graph persistent scratch _ _ handles nameHandles levelHandles raw destination size base count rules Before After Extension CountBound Length RuleOwned RuleBeyond Rules).
 - split;[exact(permanent_cv_above_retained _ _ destination size(add q(W 1))(U destination+U size)Extension CvOwned CvBeyond Above)|].
   intros actualBase actualCount BaseRead CountRead;pose proof(Cell 7%nat ltac:(lia))as Same7;change(readWord final(tier0 68)(add q(W 7))=readWord m(tier0 68)(add q(W 7)))in Same7;rewrite Same7 in BaseRead;pose proof(Cell 8%nat ltac:(lia))as Same8;change(readWord final(tier0 68)(add q(W 8))=readWord m(tier0 68)(add q(W 8)))in Same8;rewrite Same8 in CountRead.
   destruct(RuleRanges actualBase actualCount BaseRead CountRead)as[Bound[Range Lower]].
   split;[exact Bound|split;[|exact Lower]].
   eapply permanent_owned_growth;[exact Range|exact(proj1(permanent_extended_owned _ _ _ _ Extension))|exact(permanent_extended_growth _ _ _ _ Extension)].
Qed.
End AguaLFrontInductiveInstallRecAbove.
Print Assumptions AguaLFrontInductiveInstallRecAbove.permanent_rec_extended_above.
