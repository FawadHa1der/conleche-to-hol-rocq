(** Complete installed type and constructor meanings are retained while
    an earlier disjoint pointer table is filled and later records are added. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontTenSourceState
 AguaLFrontInductiveWorkBlock AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentGeometry
 AguaLFrontInductivePermanentWords AguaLFrontInductivePermanentExtension AguaLFrontInductiveInstallAbove
 AguaLFrontInductiveTypeTail AguaLFrontInductiveCtorMeaning AguaLFrontInductiveCapsLayout.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontTenSourceState
 AguaLFrontInductiveWorkBlock AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentGeometry
 AguaLFrontInductivePermanentWords AguaLFrontInductivePermanentExtension AguaLFrontInductiveInstallAbove
 AguaLFrontInductiveTypeTail AguaLFrontInductiveCtorMeaning AguaLFrontInductiveCapsLayout.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveInstallRecordAbove.
Local Opaque U W add.
Theorem permanent_type_extended_above names levels lists graph persistent scratch m final handles nameHandles levelHandles raw base size q cv:
 TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles raw->
 TenSourceState names levels lists graph persistent scratch final handles nameHandles levelHandles raw->
 PermanentExtension m final base size->PermanentOwned m q(W 20)->U base+U size<=U q->
 PermanentCvAbove m(add q(W 1))(U base+U size)->PermanentTypeMeaning levels m q cv->
 PermanentTypeMeaning levels final q cv/\PermanentCvAbove final(add q(W 1))(U base+U size).
Proof.
 intros Before After Extension Owned Beyond Above[Tag[Cv Caps]].
 assert(CvOwned:PermanentOwned m(add q(W 1))(W 4)).
 { apply permanent_subblock with(base:=q)(size:=W 20);[exact Owned|change(1<20);lia|change(1+4<=20);lia]. }
 assert(CvBeyond:U base+U size<=U(add q(W 1))).
 { rewrite(proj1(work_block_address m 68 q(W 20)(W 1)(proj1 Owned)(proj2 Owned)ltac:(change(1<20);lia)));change(U(W 1))with 1;lia. }
 split.
 - split.
   + pose proof(permanent_extension_above_cell _ _ _ _ _ _ (W 0)Extension Owned Beyond ltac:(change(0<20);lia))as Same;rewrite add_zero in Same;rewrite Same;exact Tag.
   + split.
     * exact(permanent_cv_extended_above names levels lists graph persistent scratch _ _ handles nameHandles levelHandles raw base size(add q(W 1))cv Before After Extension CvOwned CvBeyond Above Cv).
     * assert(CapsOwned:PermanentOwned m(add q(W 5))(W 15)).
       { apply permanent_subblock with(base:=q)(size:=W 20);[exact Owned|change(5<20);lia|change(5+15<=20);lia]. }
       assert(CapsBeyond:U base+U size<=U(add q(W 5))).
       { rewrite(proj1(work_block_address m 68 q(W 20)(W 5)(proj1 Owned)(proj2 Owned)ltac:(change(5<20);lia)));change(U(W 5))with 5;lia. }
       intros index Bound;rewrite permanent_address_add;rewrite(permanent_extension_above_cell _ _ _ _ _ _ _ Extension CapsOwned CapsBeyond).
       -- rewrite <-permanent_address_add;apply Caps;exact Bound.
       -- rewrite(permanent_offset_unsigned(W 15)index);change(U(W 15))with 15;lia.
 - exact(permanent_cv_above_retained _ _ base size(add q(W 1))(U base+U size)Extension CvOwned CvBeyond Above).
Qed.
Theorem permanent_ctor_extended_above names levels lists graph persistent scratch m final handles nameHandles levelHandles raw base size q cv params fields:
 TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles raw->
 TenSourceState names levels lists graph persistent scratch final handles nameHandles levelHandles raw->
 PermanentExtension m final base size->PermanentOwned m q(W 7)->U base+U size<=U q->
 PermanentCvAbove m(add q(W 1))(U base+U size)->PermanentCtorMeaning levels m q cv params fields->
 PermanentCtorMeaning levels final q cv params fields/\PermanentCvAbove final(add q(W 1))(U base+U size).
Proof.
 intros Before After Extension Owned Beyond Above[Tag[Cv[Params Fields]]].
 assert(CvOwned:PermanentOwned m(add q(W 1))(W 4)).
 { apply permanent_subblock with(base:=q)(size:=W 7);[exact Owned|change(1<7);lia|change(1+4<=7);lia]. }
 assert(CvBeyond:U base+U size<=U(add q(W 1))).
 { rewrite(proj1(work_block_address m 68 q(W 7)(W 1)(proj1 Owned)(proj2 Owned)ltac:(change(1<7);lia)));change(U(W 1))with 1;lia. }
 split.
 - split.
   + pose proof(permanent_extension_above_cell _ _ _ _ _ _ (W 0)Extension Owned Beyond ltac:(change(0<7);lia))as Same;rewrite add_zero in Same;rewrite Same;exact Tag.
   + split.
     * exact(permanent_cv_extended_above names levels lists graph persistent scratch _ _ handles nameHandles levelHandles raw base size(add q(W 1))cv Before After Extension CvOwned CvBeyond Above Cv).
     * split.
       -- rewrite(permanent_extension_above_cell _ _ _ _ _ _ (W 5)Extension Owned Beyond ltac:(change(5<7);lia));exact Params.
       -- rewrite(permanent_extension_above_cell _ _ _ _ _ _ (W 6)Extension Owned Beyond ltac:(change(6<7);lia));exact Fields.
 - exact(permanent_cv_above_retained _ _ base size(add q(W 1))(U base+U size)Extension CvOwned CvBeyond Above).
Qed.
End AguaLFrontInductiveInstallRecordAbove.
Print Assumptions AguaLFrontInductiveInstallRecordAbove.permanent_ctor_extended_above.
