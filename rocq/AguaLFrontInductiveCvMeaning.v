(** Physical permanent constant values, including every parameter name and
    nested expression, interpreted through the explicit UTF-8 decoder. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaMemory
 AguaLFrontNameMeaning AguaLFrontParamPutValues AguaLFrontParamSlice AguaLFrontDeclRowMeaning
 AguaLFrontUtf8Declarations AguaLFrontInductivePermanentWords.
Import ListNotations X64Words AguaL AguaLArenaMemory
 AguaLFrontNameMeaning AguaLFrontParamPutValues AguaLFrontParamSlice AguaLFrontDeclRowMeaning
 AguaLFrontUtf8Declarations AguaLFrontInductivePermanentWords.
Unset Implicit Arguments.
Module AguaLFrontInductiveCvMeaning.
Definition PermanentCvFields m q nh th base count:=
 readWord m(tier0 68)q=nh/\
 readWord m(tier0 68)(add q(W 1))=add base(W 1)/\
 readWord m(tier0 68)(add q(W 2))=count/\
 readWord m(tier0 68)(add q(W 3))=th.
Definition PermanentCvMeaning levels m q decoded:=exists nh th base count cv,
 PermanentCvFields m q nh th base count/\ParamSlice m base count/\
 FrontNameMeaning m nh(cv_name cv)/\
 Forall2(FrontNameMeaning m)(paramWords m base count)(cv_lparams cv)/\
 FullExpressionReadback levels m th(cv_type cv)/\decodeConstant cv=Some decoded.
End AguaLFrontInductiveCvMeaning.
