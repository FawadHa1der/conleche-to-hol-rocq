(** Actual declaration-row publication writes array 67 while retaining the
    entire permanent arena. Full name/expression readback is transported by
    the concrete frontend state on each side. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax Frontend X64Words AguaL AguaLArenaMemory AguaLFrontTenSourceState
 AguaLFrontParamPutRoom AguaLFrontParamPutValues AguaLFrontInductiveWorkBlock
 AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentGeometry
 AguaLFrontInductiveCvMeaning AguaLFrontInductiveCvMeaningFrame AguaLFrontInductivePermanentRuleVector AguaLFrontInductivePermanentRuleFrame
 AguaLFrontInductiveTypeTail AguaLFrontInductiveCapsLayout AguaLFrontInductiveCtorMeaning AguaLFrontInductiveRecMeaning
 AguaLFrontInductiveInstallAbove AguaLFrontInductiveInstallRecAbove AguaLFrontInductiveInstallInfo AguaLFrontInductiveInstallMap.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontTenSourceState
 AguaLFrontParamPutRoom AguaLFrontParamPutValues AguaLFrontInductiveWorkBlock
 AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentGeometry
 AguaLFrontInductiveCvMeaning AguaLFrontInductiveCvMeaningFrame AguaLFrontInductivePermanentRuleVector AguaLFrontInductivePermanentRuleFrame
 AguaLFrontInductiveTypeTail AguaLFrontInductiveCapsLayout AguaLFrontInductiveCtorMeaning AguaLFrontInductiveRecMeaning
 AguaLFrontInductiveInstallAbove AguaLFrontInductiveInstallRecAbove AguaLFrontInductiveInstallInfo AguaLFrontInductiveInstallMap.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveInstallInfoArray.
Local Opaque U W add.
Theorem permanent_owned_array m final base size:
 words final(tier0 68)=words m(tier0 68)->PermanentOwned m base size->PermanentOwned final base size.
Proof. intros Array Owned;unfold PermanentOwned,ParamReady,ParamSmall,WorkBlock,readWord in *;rewrite Array;exact Owned. Qed.
Theorem permanent_info_array names levels lists graph persistent scratch m final handles nameHandles levelHandles raw lower q info:
 TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles raw->
 TenSourceState names levels lists graph persistent scratch final handles nameHandles levelHandles raw->
 words final(tier0 68)=words m(tier0 68)->PermanentIndInfo levels m lower q info->PermanentIndInfo levels final lower q info.
Proof.
 intros Before After Array[Beyond Meaning].
 assert(Read:forall pointer,readWord final(tier0 68)pointer=readWord m(tier0 68)pointer)by(intro pointer;unfold readWord;rewrite Array;reflexivity).
 assert(Owned:forall base size,PermanentOwned m base size->PermanentOwned final base size)by(intros;apply permanent_owned_array with(m:=m);assumption).
 assert(Cv:forall pointer cv,PermanentCvMeaning levels m pointer cv->PermanentCvMeaning levels final pointer cv).
 { intros pointer cv Original;eapply permanent_cv_meaning_frame;[exact Before|exact After|exact Original|intros;apply Read| |rewrite Read;lia].
   intros;unfold paramWords;apply map_ext;intro index;apply Read. }
 assert(CvAbove:forall pointer,PermanentCvAbove m pointer lower->PermanentCvAbove final pointer lower).
 { intros pointer Above base Pointer;rewrite Read in Pointer;exact(Above base Pointer). }
 split;[exact Beyond|];destruct info as[val|val value hint|val|val caps|val params fields|val major minor rules];try contradiction;cbn in Meaning|-*.
 - destruct Meaning as[Caps[Block[[Tag[Constant Capabilities]]Above]]].
   split;[exact Caps|split;[apply Owned;exact Block|split;[|apply CvAbove;exact Above]]].
   split;[rewrite Read;exact Tag|split;[apply Cv;exact Constant|intros index Bound;rewrite Read;apply Capabilities;exact Bound]].
 - destruct Meaning as[Block[[Tag[Constant[Params Fields]]]Above]].
   split;[apply Owned;exact Block|split;[|apply CvAbove;exact Above]].
   split;[rewrite Read;exact Tag|split;[apply Cv;exact Constant|split;rewrite Read;assumption]].
 - destruct Meaning as[Block[[Tag[Constant[Major[Minor(base&count&Base&Count&Length&Rules)]]]][Parameters Ranges]]].
   split;[apply Owned;exact Block|split].
   + split;[rewrite Read;exact Tag|split;[apply Cv;exact Constant|split;[rewrite Read;exact Major|split;[rewrite Read;exact Minor|]]]].
     exists base,count;split;[rewrite Read;exact Base|split;[rewrite Read;exact Count|split;[exact Length|]]].
     intros index rule Found;destruct(Rules index rule Found)as[RuleOwned RuleMeaning];split;[apply Owned;exact RuleOwned|].
     eapply permanent_rule_meaning_frame;[exact Before|exact After|exact RuleMeaning|intros;apply Read].
   + split;[apply CvAbove;exact Parameters|].
     intros base' count' Base' Count';rewrite Read in Base',Count';destruct(Ranges base' count' Base' Count')as[Bound[Range Lower]].
     split;[exact Bound|split;[apply Owned;exact Range|exact Lower]].
Qed.
Theorem permanent_info_vector_array names levels lists graph persistent scratch m final handles nameHandles levelHandles raw lower base infos:
 TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles raw->
 TenSourceState names levels lists graph persistent scratch final handles nameHandles levelHandles raw->
 words final(tier0 68)=words m(tier0 68)->PermanentInfoVector levels m lower base infos->PermanentInfoVector levels final lower base infos.
Proof.
 intros Before After Array Vector index info Found;destruct(Vector index info Found)as[q[Read Meaning]];exists q;split.
 - unfold readWord in *;rewrite Array;exact Read.
 - exact(permanent_info_array names levels lists graph persistent scratch m final handles nameHandles levelHandles raw lower q info Before After Array Meaning).
Qed.
End AguaLFrontInductiveInstallInfoArray.
Print Assumptions AguaLFrontInductiveInstallInfoArray.permanent_info_vector_array.
