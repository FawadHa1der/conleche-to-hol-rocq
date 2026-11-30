(** Complete previously installed constant meanings persist across later
    permanent allocations and source-graph extensions. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax Frontend X64Words AguaL AguaLArenaMemory AguaLFrontParamPutRoom AguaLFrontParamPutPrefix
 AguaLFrontInductiveWorkBlock AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentGeometry AguaLFrontInductivePermanentWords
 AguaLFrontInductiveCvMeaning AguaLFrontInductiveTypeTail AguaLFrontInductiveCapsLayout AguaLFrontInductiveCtorMeaning AguaLFrontInductiveRecMeaning
 AguaLFrontInductivePermanentRuleVector AguaLFrontInductiveInstallAbove AguaLFrontInductiveInstallRecAbove AguaLFrontInductiveInstallInfo
 AguaLFrontInductiveReadbackFrame AguaLFrontInductivePrefixRead.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontParamPutRoom AguaLFrontParamPutPrefix
 AguaLFrontInductiveWorkBlock AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentGeometry AguaLFrontInductivePermanentWords
 AguaLFrontInductiveCvMeaning AguaLFrontInductiveTypeTail AguaLFrontInductiveCapsLayout AguaLFrontInductiveCtorMeaning AguaLFrontInductiveRecMeaning
 AguaLFrontInductivePermanentRuleVector AguaLFrontInductiveInstallAbove AguaLFrontInductiveInstallRecAbove AguaLFrontInductiveInstallInfo
 AguaLFrontInductiveReadbackFrame AguaLFrontInductivePrefixRead.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveInfoPrefix.
Local Opaque U W add.
Theorem permanent_cv_above_prefix m final q lower:
 PermanentOwned m q(W 4)->ParamPrefix m final(readWord m(tier0 68)(W 0))->
 PermanentCvAbove m q lower->PermanentCvAbove final q lower.
Proof.
 intros Owned Prefix Above base Pointer;rewrite(permanent_prefix_cell _ _ _ _ (W 1)Owned Prefix ltac:(change(1<4);lia))in Pointer.
 exact(Above base Pointer).
Qed.
Theorem permanent_info_prefix levels nextLevels m final lower q info:
 InductiveReadbackFrame levels nextLevels m final->ParamReady final->
 ParamPrefix m final(readWord m(tier0 68)(W 0))->
 U(readWord m(tier0 68)(W 0))<=U(readWord final(tier0 68)(W 0))->
 PermanentIndInfo levels m lower q info->PermanentIndInfo nextLevels final lower q info.
Proof.
 intros Readback Ready Prefix Growth[Beyond Meaning].
 assert(Owned:forall base size,PermanentOwned m base size->PermanentOwned final base size).
 { intros base size Block;eapply permanent_owned_growth;[exact Block|exact Ready|exact Growth]. }
 assert(Cv:forall pointer cv,PermanentOwned m pointer(W 4)->PermanentCvMeaning levels m pointer cv->PermanentCvMeaning nextLevels final pointer cv).
 { intros pointer cv Block Constant;exact(permanent_cv_prefix_readback levels nextLevels m final pointer cv Readback Block Prefix Growth Constant). }
 split;[exact Beyond|];destruct info as[val|val value hint|val|val caps|val params fields|val major minor rules];try contradiction;cbn in Meaning|-*.
 - destruct Meaning as[Caps[Block[[Tag[Constant Capabilities]]Above]]].
   assert(CvOwned:PermanentOwned m(add q(W 1))(W 4))by(eapply permanent_subblock;[exact Block|change(1<20);lia|change(1+4<=20);lia]).
   assert(CapsOwned:PermanentOwned m(add q(W 5))(W 15))by(eapply permanent_subblock;[exact Block|change(5<20);lia|change(5+15<=20);lia]).
   split;[exact Caps|split;[apply Owned;exact Block|split;[|exact(permanent_cv_above_prefix _ _ _ _ CvOwned Prefix Above)]]].
   split;[rewrite(permanent_prefix_base _ _ _ _ Block Prefix ltac:(change(0<20);lia));exact Tag|split;[apply Cv;assumption|]].
   intros index Bound;rewrite(permanent_prefix_natural _ _ _ _ index CapsOwned Prefix ltac:(change(Z.of_nat index<15);lia));apply Capabilities;exact Bound.
 - destruct Meaning as[Block[[Tag[Constant[Params Fields]]]Above]].
   assert(CvOwned:PermanentOwned m(add q(W 1))(W 4))by(eapply permanent_subblock;[exact Block|change(1<7);lia|change(1+4<=7);lia]).
   split;[apply Owned;exact Block|split;[|exact(permanent_cv_above_prefix _ _ _ _ CvOwned Prefix Above)]].
   split;[rewrite(permanent_prefix_base _ _ _ _ Block Prefix ltac:(change(0<7);lia));exact Tag|split;[apply Cv;assumption|split]].
   + rewrite(permanent_prefix_cell _ _ _ _ (W 5)Block Prefix ltac:(change(5<7);lia));exact Params.
   + rewrite(permanent_prefix_cell _ _ _ _ (W 6)Block Prefix ltac:(change(6<7);lia));exact Fields.
 - destruct Meaning as[Block[[Tag[Constant[Major[Minor(base&count&Base&Count&Length&Rules)]]]][Parameters Ranges]]].
   assert(CvOwned:PermanentOwned m(add q(W 1))(W 4))by(eapply permanent_subblock;[exact Block|change(1<9);lia|change(1+4<=9);lia]).
   assert(Read7:readWord final(tier0 68)(add q(W 7))=readWord m(tier0 68)(add q(W 7)))by exact(permanent_prefix_cell _ _ _ _ (W 7)Block Prefix ltac:(change(7<9);lia)).
   assert(Read8:readWord final(tier0 68)(add q(W 8))=readWord m(tier0 68)(add q(W 8)))by exact(permanent_prefix_cell _ _ _ _ (W 8)Block Prefix ltac:(change(8<9);lia)).
   split;[apply Owned;exact Block|split].
   + split;[rewrite(permanent_prefix_base _ _ _ _ Block Prefix ltac:(change(0<9);lia));exact Tag|split;[apply Cv;assumption|split]].
     * rewrite(permanent_prefix_cell _ _ _ _ (W 5)Block Prefix ltac:(change(5<9);lia));exact Major.
     * split;[rewrite(permanent_prefix_cell _ _ _ _ (W 6)Block Prefix ltac:(change(6<9);lia));exact Minor|].
       exists base,count;split;[rewrite Read7;exact Base|split;[rewrite Read8;exact Count|split;[exact Length|]]].
       intros index rule Found;destruct(Rules index rule Found)as[RuleOwned RuleMeaning];split;[apply Owned;exact RuleOwned|].
       eapply permanent_rule_readback_frame;[exact Readback|exact RuleMeaning|].
       intros offset Bound;exact(permanent_prefix_natural _ _ _ _ offset RuleOwned Prefix ltac:(change(Z.of_nat offset<11);lia)).
   + split;[exact(permanent_cv_above_prefix _ _ _ _ CvOwned Prefix Parameters)|].
     intros otherBase otherCount OtherBase OtherCount;rewrite Read7 in OtherBase;rewrite Read8 in OtherCount.
     destruct(Ranges otherBase otherCount OtherBase OtherCount)as[Small[Range Lower]].
     split;[exact Small|split;[apply Owned;exact Range|exact Lower]].
Qed.
End AguaLFrontInductiveInfoPrefix.
Print Assumptions AguaLFrontInductiveInfoPrefix.permanent_info_prefix.
