(** Exact emitted regular-hints object reader, retaining key, colon and
    numeric sentinel checks in their actual evaluation order. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontQuotedNatCode
 AguaLFrontKeyEndCode AguaLFrontKeyDispatchCode AguaLFrontKeyGroups AguaLFrontValueAtCode AguaLFrontHintsNumCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontQuotedNatCode
 AguaLFrontKeyEndCode AguaLFrontKeyDispatchCode AguaLFrontKeyGroups AguaLFrontValueAtCode AguaLFrontHintsNumCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontHintsObjCode.
Definition hintsObjRest keyName classifyName valueName numName:=Seq(Call[1%nat]keyName[Binary BAdd(Var 0)(Const(W 1))])
 (Seq(Ite(Compare Eq(Var 1)(Const(W 0)))hintsNumFail Skip)
 (Seq(Call[2%nat]classifyName[Var 0;Binary BSub(Var 1)(Binary BAdd(Var 0)(Const(W 1)))])
 (Seq(Ite(Compare Ne(Var 2)(Const(W 51)))hintsNumFail Skip)
 (Seq(Call[3%nat]valueName[Var 0;Var 1])
 (Seq(Ite(Compare Eq(Var 3)(Var 0))hintsNumFail Skip)
 (Seq(Call[4%nat]numName[Var 3])(Return[Var 4]))))))).
Definition hintsObjBody keyName classifyName valueName numName:=
 Seq(Ite(CNot(quotedNatQuote 0))hintsNumFail Skip)(hintsObjRest keyName classifyName valueName numName).
Definition exactHintsObj keyName classifyName valueName numName:=FunDecl 1 5(hintsObjBody keyName classifyName valueName numName).
Definition hintsObjValue m index:=if quoteAt m index then
 let ending:=keyEndValue m(add index(W 1))in if eqb ending(W 0)then W 0 else
 let key:=keyAtValue frontKeyGroups m index(sub ending(add index(W 1)))in
 if negb(eqb key(W 51))then W 0 else let value:=valueAtValue m index ending in
 if eqb value index then W 0 else hintsNumValue m value
 else W 0.
End AguaLFrontHintsObjCode.
