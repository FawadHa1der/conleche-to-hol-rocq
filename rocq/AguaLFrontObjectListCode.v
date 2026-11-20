(** The exact shared emitted template of scan_rules and the three mutual
    declaration-list validators. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontByteGuard.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontByteGuard.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontObjectListCode.
Definition objectListFail:=Return[Const(W 0)].
Definition objectListIncrement:=Assign 0(Binary BAdd(Var 0)(Const(W 1))).
Definition objectListWhitespace:=COr(Compare Eq(Var 3)(Const(W 32)))
 (COr(Compare Eq(Var 3)(Const(W 9)))(Compare Eq(Var 3)(Const(W 13)))).
Definition objectListClose:=Seq(Ite(CAnd(Compare Ne(Var 2)(Const(W 0)))(Compare Ne(Var 1)(Const(W 0))))objectListFail Skip)
 (Return[Binary BAdd(Var 0)(Const(W 1))]).
Definition objectListComma:=Seq(Ite(Compare Ne(Var 2)(Const(W 0)))objectListFail Skip)
 (Seq objectListIncrement(Assign 2(Const(W 1)))).
Definition objectListSave:=Seq(Assign 1(Binary BAdd(Var 1)(Const(W 1))))(Seq(Assign 0(Var 4))(Assign 2(Const(W 0)))).
Definition objectListElement child:=Seq(Ite(Compare Eq(Var 2)(Const(W 0)))objectListFail Skip)
 (Seq(Call[4%nat]child[Var 0])
 (Seq(Ite(Compare Eq(Var 4)(Const(W 0)))objectListFail Skip)
 (Seq(Ite(Compare Ule(Var 4)(Var 0))objectListFail Skip)objectListSave))).
Definition objectListCases child:=Ite objectListWhitespace objectListIncrement
 (Ite(Compare Eq(Var 3)(Const(W 93)))objectListClose
 (Ite(Compare Eq(Var 3)(Const(W 44)))objectListComma
 (Ite(Compare Eq(Var 3)(Const(W 123)))(objectListElement child)objectListFail))).
Definition objectListIteration child:=Seq(Assign 3(Ld8 243(Var 0)))(objectListCases child).
Definition objectListLoop child:=While(Compare Ult(Var 0)(Len8 243))(objectListIteration child).
Definition objectListBody child:=Seq(Ite(byteGuard 0(W 91))
 (Seq objectListIncrement(Seq(Assign 2(Const(W 1)))(objectListLoop child)))Skip)objectListFail.
Definition exactObjectList child:=FunDecl 1 5(objectListBody child).
Definition objectListNext s:=setLoc(setLoc(setLoc s 1(add(locals s 1%nat)(W 1)))0(locals s 4%nat))2(W 0).
Definition objectListElementModel(value:mem->word->word)s:=
 if eqb(locals s 2%nat)(W 0)then(Returned[W 0],s)else
 let ending:=value(heap s)(locals s 0%nat)in let ready:=setLoc s 4 ending in
 if eqb ending(W 0)then(Returned[W 0],ready)else
 if U ending<=?U(locals s 0%nat)then(Returned[W 0],ready)else(Normal,objectListNext ready).
Definition objectListCasesModel value s:=
 let c:=locals s 3%nat in
 if eqb c(W 32)||(eqb c(W 9)||eqb c(W 13))then(Normal,setLoc s 0(add(locals s 0%nat)(W 1)))else
 if eqb c(W 93)then(Returned[if negb(eqb(locals s 2%nat)(W 0))&&negb(eqb(locals s 1%nat)(W 0))
   then W 0 else add(locals s 0%nat)(W 1)],s)else
 if eqb c(W 44)then if negb(eqb(locals s 2%nat)(W 0))then(Returned[W 0],s)
   else(Normal,setLoc(setLoc s 0(add(locals s 0%nat)(W 1)))2(W 1))else
 if eqb c(W 123)then objectListElementModel value s else(Returned[W 0],s).
Definition objectListIterationModel value s:=objectListCasesModel value
 (setLoc s 3(W(UB(getD(B 0)(bytes(heap s)243)(U(locals s 0%nat)))))).
End AguaLFrontObjectListCode.
