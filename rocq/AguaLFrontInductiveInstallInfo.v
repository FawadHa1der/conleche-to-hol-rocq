(** Complete physical ConstantInfo meanings and the reachable allocation ranges
    which keep them valid while earlier pointer tables are filled. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax Frontend X64Words AguaL AguaLArenaMemory AguaLFrontTenSourceState
 AguaLFrontInductiveWorkBlock AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentGeometry
 AguaLFrontInductivePermanentExtension AguaLFrontInductiveInstallAbove AguaLFrontInductiveInstallRecAbove
 AguaLFrontInductiveInstallRecordAbove AguaLFrontInductiveTypeTail AguaLFrontInductiveCtorMeaning AguaLFrontInductiveRecMeaning.
Import X64Words AguaL AguaLArenaMemory AguaLFrontTenSourceState
 AguaLFrontInductiveWorkBlock AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentGeometry
 AguaLFrontInductivePermanentExtension AguaLFrontInductiveInstallAbove AguaLFrontInductiveInstallRecAbove
 AguaLFrontInductiveInstallRecordAbove AguaLFrontInductiveTypeTail AguaLFrontInductiveCtorMeaning AguaLFrontInductiveRecMeaning.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveInstallInfo.
Definition PermanentIndInfo levels m lower q info:=lower<=U q /\
 match info with
 | CIInd cv caps=>caps=defaultCaps/\PermanentOwned m q(W 20)/\PermanentTypeMeaning levels m q cv/\PermanentCvAbove m(add q(W 1))lower
 | CICtor cv params fields=>PermanentOwned m q(W 7)/\PermanentCtorMeaning levels m q cv params fields/\PermanentCvAbove m(add q(W 1))lower
 | CIRec cv major minor rules=>PermanentOwned m q(W 9)/\PermanentRecMeaning levels m q cv major minor rules/\PermanentRecAbove m q lower
 | _=>False
 end.
Local Opaque U W add.
Lemma permanent_cv_above_weaken m q lower upper:lower<=upper->PermanentCvAbove m q upper->PermanentCvAbove m q lower.
Proof. intros Le Above base Pointer;pose proof(Above base Pointer);lia. Qed.
Lemma permanent_rec_above_weaken m q lower upper:lower<=upper->PermanentRecAbove m q upper->PermanentRecAbove m q lower.
Proof. intros Le[Cv Rules];split;[eapply permanent_cv_above_weaken;eassumption|]. intros base count Base Count;destruct(Rules base count Base Count)as[Bound[Owned After]];split;[exact Bound|split;[exact Owned|lia]]. Qed.
Theorem permanent_info_weaken levels m lower upper q info:lower<=upper->PermanentIndInfo levels m upper q info->PermanentIndInfo levels m lower q info.
Proof.
 intros Le[After Meaning];split;[lia|];destruct info as[val|val value hint|val|val caps|val params fields|val major minor rules];try contradiction;cbn in Meaning|-*.
 - destruct Meaning as[Caps[Owned[TypeMeaning Above]]];split;[exact Caps|split;[exact Owned|split;[exact TypeMeaning|]]];eapply permanent_cv_above_weaken;eassumption.
 - destruct Meaning as[Owned[Ctor Above]];split;[exact Owned|split;[exact Ctor|]];eapply permanent_cv_above_weaken;eassumption.
 - destruct Meaning as[Owned[Rec Above]];split;[exact Owned|split;[exact Rec|]];eapply permanent_rec_above_weaken;eassumption.
Qed.
Theorem permanent_info_extended names levels lists graph persistent scratch m final handles nameHandles levelHandles raw destination size q info:
 TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles raw->
 TenSourceState names levels lists graph persistent scratch final handles nameHandles levelHandles raw->
 PermanentExtension m final destination size->PermanentIndInfo levels m(U destination+U size)q info->
 PermanentIndInfo levels final(U destination+U size)q info.
Proof.
 intros Before After Extension[Beyond Meaning];split;[exact Beyond|];destruct info as[val|val value hint|val|val caps|val params fields|val major minor rules];try contradiction;cbn in Meaning|-*.
 - destruct Meaning as[Caps[Owned[TypeMeaning Above]]].
   destruct(permanent_type_extended_above names levels lists graph persistent scratch _ _ handles nameHandles levelHandles raw destination size q val Before After Extension Owned Beyond Above TypeMeaning)as[FinalMeaning FinalAbove].
   split;[exact Caps|split;[|split;assumption]].
   eapply permanent_owned_growth;[exact Owned|exact(proj1(permanent_extended_owned _ _ _ _ Extension))|exact(permanent_extended_growth _ _ _ _ Extension)].
 - destruct Meaning as[Owned[Ctor Above]].
   destruct(permanent_ctor_extended_above names levels lists graph persistent scratch _ _ handles nameHandles levelHandles raw destination size q val params fields Before After Extension Owned Beyond Above Ctor)as[FinalMeaning FinalAbove].
   split;[|split;assumption].
   eapply permanent_owned_growth;[exact Owned|exact(proj1(permanent_extended_owned _ _ _ _ Extension))|exact(permanent_extended_growth _ _ _ _ Extension)].
 - destruct Meaning as[Owned[Rec Above]].
   destruct(permanent_rec_extended_above names levels lists graph persistent scratch _ _ handles nameHandles levelHandles raw destination size q val major minor rules Before After Extension Owned Beyond Above Rec)as[FinalMeaning FinalAbove].
   split;[|split;assumption].
   eapply permanent_owned_growth;[exact Owned|exact(proj1(permanent_extended_owned _ _ _ _ Extension))|exact(permanent_extended_growth _ _ _ _ Extension)].
Qed.
End AguaLFrontInductiveInstallInfo.
Print Assumptions AguaLFrontInductiveInstallInfo.permanent_info_extended.
