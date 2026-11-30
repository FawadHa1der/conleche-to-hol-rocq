(** Keep the original global allocation boundary even when a traversal writes
    only one subrange of the block pointer table. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax Frontend X64Words AguaL AguaLArenaMemory AguaLFrontTenSourceState
 AguaLFrontInductiveWorkBlock AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentGeometry
 AguaLFrontInductivePermanentExtension AguaLFrontInductiveInstallAbove AguaLFrontInductiveInstallRecAbove
 AguaLFrontInductiveInstallInfo AguaLFrontInductiveInstallRecordAbove AguaLFrontInductiveTypeTail AguaLFrontInductiveCtorMeaning AguaLFrontInductiveRecMeaning.
Import X64Words AguaL AguaLArenaMemory AguaLFrontTenSourceState
 AguaLFrontInductiveWorkBlock AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentGeometry
 AguaLFrontInductivePermanentExtension AguaLFrontInductiveInstallAbove AguaLFrontInductiveInstallRecAbove
 AguaLFrontInductiveInstallInfo AguaLFrontInductiveInstallRecordAbove AguaLFrontInductiveTypeTail AguaLFrontInductiveCtorMeaning AguaLFrontInductiveRecMeaning.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveInstallInfoLower.
Local Opaque U W add.
Theorem permanent_info_extended_lower names levels lists graph persistent scratch m final handles nameHandles levelHandles raw destination size lower q info:
 TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles raw->
 TenSourceState names levels lists graph persistent scratch final handles nameHandles levelHandles raw->
 PermanentExtension m final destination size->U destination+U size<=lower->PermanentIndInfo levels m lower q info->
 PermanentIndInfo levels final lower q info.
Proof.
 intros Before After Extension End[Beyond Meaning].
 assert(Growth:forall q size,PermanentOwned m q size->PermanentOwned final q size).
 { intros base width Owned;eapply permanent_owned_growth;[exact Owned|exact(proj1(permanent_extended_owned _ _ _ _ Extension))|exact(permanent_extended_growth _ _ _ _ Extension)]. }
 assert(CvAbove:forall width,PermanentOwned m q width->5<=U width->
   PermanentCvAbove m(add q(W 1))lower->PermanentCvAbove final(add q(W 1))lower).
 { intros width Owned Width Above;eapply permanent_cv_above_retained;[exact Extension| | |exact Above].
   - apply permanent_subblock with(base:=q)(size:=width);[exact Owned|change(U(W 1))with 1;lia|change(U(W 1))with 1;change(U(W 4))with 4;lia].
   - rewrite(proj1(work_block_address m 68 q width(W 1)(proj1 Owned)(proj2 Owned)ltac:(change(U(W 1))with 1;lia)));change(U(W 1))with 1;lia. }
 split;[exact Beyond|];destruct info as[val|val value hint|val|val caps|val params fields|val major minor rules];try contradiction;cbn in Meaning|-*.
 - destruct Meaning as[Caps[Owned[TypeMeaning Above]]].
   destruct(permanent_type_extended_above names levels lists graph persistent scratch _ _ handles nameHandles levelHandles raw destination size q val Before After Extension Owned ltac:(lia)(permanent_cv_above_weaken _ _ _ _ End Above)TypeMeaning)as[FinalMeaning _].
   split;[exact Caps|split;[apply Growth;exact Owned|split;[exact FinalMeaning|]]].
   exact(CvAbove(W 20)Owned ltac:(change(5<=20);lia)Above).
 - destruct Meaning as[Owned[Ctor Above]].
   destruct(permanent_ctor_extended_above names levels lists graph persistent scratch _ _ handles nameHandles levelHandles raw destination size q val params fields Before After Extension Owned ltac:(lia)(permanent_cv_above_weaken _ _ _ _ End Above)Ctor)as[FinalMeaning _].
   split;[apply Growth;exact Owned|split;[exact FinalMeaning|]].
   exact(CvAbove(W 7)Owned ltac:(change(5<=7);lia)Above).
 - destruct Meaning as[Owned[Rec Above]].
   destruct(permanent_rec_extended_above names levels lists graph persistent scratch _ _ handles nameHandles levelHandles raw destination size q val major minor rules Before After Extension Owned ltac:(lia)(permanent_rec_above_weaken _ _ _ _ End Above)Rec)as[FinalMeaning _].
   split;[apply Growth;exact Owned|split;[exact FinalMeaning|]].
   destruct Above as[Parameters Rules];split;[exact(CvAbove(W 9)Owned ltac:(change(5<=9);lia)Parameters)|].
   intros base count Base Count.
   rewrite(permanent_extension_above_cell _ _ _ _ _ _ (W 7)Extension Owned ltac:(lia)ltac:(change(7<9);lia))in Base.
   rewrite(permanent_extension_above_cell _ _ _ _ _ _ (W 8)Extension Owned ltac:(lia)ltac:(change(8<9);lia))in Count.
   destruct(Rules base count Base Count)as[Bound[Range Lower]];split;[exact Bound|split;[apply Growth;exact Range|exact Lower]].
Qed.
End AguaLFrontInductiveInstallInfoLower.
Print Assumptions AguaLFrontInductiveInstallInfoLower.permanent_info_extended_lower.
