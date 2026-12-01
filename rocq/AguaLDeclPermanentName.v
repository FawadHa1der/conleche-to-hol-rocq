(** Names of permanent inductive records agree with their complete source
    meanings. UTF-8 interpretation changes expression literals, not metadata. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaMemory AguaLFrontNameMeaning AguaLFrontUtf8Declarations
 AguaLFrontInductiveCvMeaning AguaLFrontInductiveTypeTail AguaLFrontInductiveCtorMeaning AguaLFrontInductiveRecMeaning AguaLFrontInductiveInstallInfo.
Import X64Words AguaL AguaLArenaMemory AguaLFrontNameMeaning AguaLFrontUtf8Declarations
 AguaLFrontInductiveCvMeaning AguaLFrontInductiveTypeTail AguaLFrontInductiveCtorMeaning AguaLFrontInductiveRecMeaning AguaLFrontInductiveInstallInfo.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLDeclPermanentName.
Theorem permanent_cv_name levels m q cv:
 PermanentCvMeaning levels m q cv->FrontNameMeaning m(readWord m(tier0 68)q)(cv_name cv).
Proof.
 intros(nh & th & base & count & before & Fields & Slice & Name & Params & TypeMeaning & Decode).
 destruct Fields as[Field Rest];destruct(decode_constant_metadata before cv Decode)as[NameSame RestMeta].
 rewrite Field,NameSame;exact Name.
Qed.
Theorem permanent_info_name levels m lower q info:
 PermanentIndInfo levels m lower q info->FrontNameMeaning m(readWord m(tier0 68)(add q(W 1)))(ci_name info).
Proof.
 intros[Range Meaning];destruct info as[cv|cv value hint|cv|cv caps|cv params fields|cv major minor rules];try contradiction;cbn[ci_name].
 - destruct Meaning as(Caps & Owned & TypeMeaning & Above);destruct TypeMeaning as(Tag & Cv & Stored);apply(permanent_cv_name levels);exact Cv.
 - destruct Meaning as(Owned & Ctor & Above);destruct Ctor as(Tag & Cv & Params & Fields);apply(permanent_cv_name levels);exact Cv.
 - destruct Meaning as(Owned & Rec & Above);destruct Rec as(Tag & Cv & Rest);apply(permanent_cv_name levels);exact Cv.
Qed.
End AguaLDeclPermanentName.
Print Assumptions AguaLDeclPermanentName.permanent_info_name.
