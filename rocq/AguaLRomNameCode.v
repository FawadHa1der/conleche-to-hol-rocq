(** Literal original reserved-name decoder and pin-vector traversal. All
    recursive and interning targets remain explicit source function names. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL.
Import ListNotations X64Words X64CompilerBin AguaL.
Unset Implicit Arguments.
Module AguaLRomNameCode.
Definition romNameBound:=Compare Ule(Const(W 4294967296))(Var 2).
Definition romNameAnon anon:=Seq(Call[2%nat]anon[])
 (Seq(Ite romNameBound(Stop(Const(W 0)))Skip)(Return[Var 2;Binary BAdd(Var 0)(Const(W 1))])).
Definition romNameStringDone:=Seq(Ite romNameBound(Stop(Const(W 0)))Skip)
 (Return[Var 2;Binary BAdd(Binary BAdd(Var 3)(Const(W 8)))(Var 4)]).
Definition romNameString put stringIntern:=
 Seq(Call[5%nat]put[Binary BAdd(Var 3)(Const(W 8));Var 4])
 (Seq(Call[2%nat]stringIntern[Var 2;Var 5;Var 4])romNameStringDone).
Definition romNameNumber numberIntern:=Seq(Call[2%nat]numberIntern[Var 2;Var 4])
 (Seq(Ite romNameBound(Stop(Const(W 0)))Skip)(Return[Var 2;Binary BAdd(Var 3)(Const(W 8))])).
Definition romNameDispatch put stringIntern numberIntern:=
 Seq(Ite(Compare Eq(Var 1)(Const(W 1)))(romNameString put stringIntern)Skip)
 (Seq(Ite(Compare Ne(Var 1)(Const(W 2)))(Stop(Const(W 0)))Skip)(romNameNumber numberIntern)).
Definition romNameParent self wordReader put stringIntern numberIntern:=
 Seq(Call[2%nat;3%nat]self[Binary BAdd(Var 0)(Const(W 1))])
 (Seq(Call[4%nat]wordReader[Var 3])(romNameDispatch put stringIntern numberIntern)).
Definition romNameTail self anon wordReader put stringIntern numberIntern:=
 Seq(Ite(Compare Eq(Var 1)(Const(W 0)))(romNameAnon anon)Skip)
 (romNameParent self wordReader put stringIntern numberIntern).
Definition romNameBody self anon wordReader put stringIntern numberIntern:=
 Seq(Assign 1(Ld8 244(Var 0)))(romNameTail self anon wordReader put stringIntern numberIntern).
Definition exactRomName self anon wordReader put stringIntern numberIntern:=FunDecl 1 6(romNameBody self anon wordReader put stringIntern numberIntern).
Definition romNamesBody self nameReader:=
 Seq(Ite(Compare Eq(Var 1)(Const(W 0)))(Return[Var 0])Skip)
 (Seq(Call[3%nat;0%nat]nameReader[Var 0])
 (Seq(St64 128(Var 2)(Var 3))
 (Seq(Call[4%nat]self[Var 0;Binary BSub(Var 1)(Const(W 1));Binary BAdd(Var 2)(Const(W 1))])(Return[Var 4])))).
Definition exactRomNames self nameReader:=FunDecl 3 5(romNamesBody self nameReader).
End AguaLRomNameCode.
