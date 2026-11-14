(** Exact emitted skip_braced scanner. Braces and brackets share one word
    nesting counter, strings are skipped structurally, and newline rejects. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontStrCloseCode AguaLFrontStrCloseValue.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontStrCloseCode AguaLFrontStrCloseValue.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontBracedCode.
Definition bracedFail:=Return[Const(W 0)].
Definition bracedIncrement:=Assign 0(Binary BAdd(Var 0)(Const(W 1))).
Definition bracedOpen:=COr(Compare Eq(Var 2)(Const(W 123)))(Compare Eq(Var 2)(Const(W 91))).
Definition bracedClose:=COr(Compare Eq(Var 2)(Const(W 125)))(Compare Eq(Var 2)(Const(W 93))).
Definition bracedPunctuation:=Ite(Compare Eq(Var 2)(Const(W 10)))bracedFail
 (Ite bracedOpen(Seq bracedIncrement(Assign 1(Binary BAdd(Var 1)(Const(W 1)))))
 (Ite bracedClose(Seq(Ite(Compare Eq(Var 1)(Const(W 0)))
 (Return[Binary BAdd(Var 0)(Const(W 1))])Skip)
 (Seq bracedIncrement(Assign 1(Binary BSub(Var 1)(Const(W 1))))))bracedIncrement)).
Definition bracedQuoted closeName:=Seq(Call[3%nat]closeName[Binary BAdd(Var 0)(Const(W 1))])
 (Seq(Ite(Compare Eq(Var 3)(Const(W 0)))bracedFail Skip)(Assign 0(Binary BAdd(Var 3)(Const(W 1))))).
Definition bracedBody closeName:=Seq(Assign 2(Ld8 243(Var 0)))
 (Ite(Compare Eq(Var 2)(Const(W 34)))(bracedQuoted closeName)bracedPunctuation).
Definition bracedLoop closeName:=While(Compare Ult(Var 0)(Len8 243))(bracedBody closeName).
Definition bracedEntry closeName:=Seq(bracedLoop closeName)bracedFail.
Definition exactSkipBraced closeName:=FunDecl 2 4(bracedEntry closeName).
Definition bracedQuotedModel s:=let ending:=strCloseValue(heap s)stringCloseClasses(add(locals s 0%nat)(W 1))in
 let ready:=setLoc s 3 ending in if eqb ending(W 0)then(Returned[W 0],ready)else(Normal,setLoc ready 0(add ending(W 1))).
Definition bracedPunctuationModel s:=
 if eqb(locals s 2%nat)(W 10)then(Returned[W 0],s)else
 let advanced:=setLoc s 0(add(locals s 0%nat)(W 1))in
 if eqb(locals s 2%nat)(W 123)||eqb(locals s 2%nat)(W 91)then
 (Normal,setLoc advanced 1(add(locals s 1%nat)(W 1)))else
 if eqb(locals s 2%nat)(W 125)||eqb(locals s 2%nat)(W 93)then
 if eqb(locals s 1%nat)(W 0)then(Returned[add(locals s 0%nat)(W 1)],s)else
 (Normal,setLoc advanced 1(sub(locals s 1%nat)(W 1)))else(Normal,advanced).
Definition bracedBodyModel s:=let c:=W(UB(getD(B 0)(bytes(heap s)243)(U(locals s 0%nat))))in
 let ready:=setLoc s 2 c in if eqb c(W 34)then bracedQuotedModel ready else bracedPunctuationModel ready.
End AguaLFrontBracedCode.
