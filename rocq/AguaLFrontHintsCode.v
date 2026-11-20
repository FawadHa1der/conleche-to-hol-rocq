(** Exact scan_hints: the two literal alternatives precede the single
    regular-object branch, and quoted failures do not fall through. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontByteGuard AguaLFrontQuotedNatCode
 AguaLFrontSkipCode AguaLFrontBinderCode AguaLFrontHintsNumCode AguaLFrontHintsObjCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontByteGuard AguaLFrontQuotedNatCode
 AguaLFrontSkipCode AguaLFrontBinderCode AguaLFrontHintsNumCode AguaLFrontHintsObjCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontHintsCode.
Definition hintsCases:list(Z*Z*Z):=[(45,7,8);(52,7,8)].
Definition hintsObjectBranch skipName objName:=Seq(Call[2%nat]skipName[Binary BAdd(Var 0)(Const(W 1))])
 (Seq(Call[3%nat]objName[Var 2])(Return[Var 3])).
Definition hintsBody matchName skipName objName:=Seq(Ite(quotedNatQuote 0)(binderTries matchName hintsCases)Skip)
 (Seq(Ite(byteGuard 0(W 123))(hintsObjectBranch skipName objName)Skip)hintsNumFail).
Definition exactHints matchName skipName objName:=FunDecl 1 4(hintsBody matchName skipName objName).
Definition hintsValue m index:=if quoteAt m index then binderChoice m index hintsCases else
 if byteGuardValue m index(W 123)then hintsObjValue m(skipValue m whitespaceClasses(add index(W 1)))else W 0.
End AguaLFrontHintsCode.
