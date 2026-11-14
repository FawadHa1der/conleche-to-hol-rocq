(** Exact optimized str_close loop from pinned L.Examples, including
    control-byte rejection and the escaped-byte lookahead checks. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontEscapeRun.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontEscapeRun.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontStrCloseCode.
Definition stringCloseClasses:=map(fun n=>if Nat.ltb n 32||Nat.eqb n 34||Nat.eqb n 92 then B 1 else B 0)(seq 0 256).
Definition strCloseTailBody:=
  Ite(Compare Ult(Var 0)(Len8 243))
    (Seq(Assign 1(Ld8 243(Var 0)))
      (Ite(Compare Eq(Var 1)(Const(W 34)))(Return[Var 0])
        (Ite(Compare Eq(Var 1)(Const(W 92)))
          (Ite(Compare Ult(Binary BAdd(Var 0)(Const(W 1)))(Len8 243))
            (Seq(Ite(Compare Ult(Ld8 243(Binary BAdd(Var 0)(Const(W 1))))(Const(W 32)))
              (Return[Const(W 0)])Skip)(Assign 0(Binary BAdd(Var 0)(Const(W 2)))))
            (Return[Const(W 0)]))
          (Return[Const(W 0)]))))Skip.
Definition strCloseIteration classes:=Seq(Scan8 0(ArrBytes 243)(Var 0)(Len8 243)classes)strCloseTailBody.
Definition strCloseLoop classes:=While(Compare Ult(Var 0)(Len8 243))(strCloseIteration classes).
Definition strCloseBody classes:=Seq(strCloseLoop classes)(Return[Const(W 0)]).
Definition exactStrClose classes:=FunDecl 1 2(strCloseBody classes).
Inductive closeResult:=CloseDone:word->closeResult|CloseNext:word->closeResult.
Definition strCloseByte m index:=W(UB(getD(B 0)(bytes m 243)(U index))).
Definition strCloseTailModel m index:=
  if U index<?U(len8 m 243) then
    if eqb(strCloseByte m index)(W 34)then CloseDone index else
    if eqb(strCloseByte m index)(W 92)then
      if U(add index(W 1))<?U(len8 m 243)then
        if U(strCloseByte m(add index(W 1)))<?U(W 32)then CloseDone(W 0)else CloseNext(add index(W 2))
      else CloseDone(W 0)
    else CloseDone(W 0)
  else CloseNext index.
Definition strCloseStepModel m classes index:=strCloseTailModel m(escapeScan m classes(len8 m 243)index).
Fixpoint strCloseModel fuel m classes index:=match fuel with
  | O=>None
  | Datatypes.S fuel=>if U index<?U(len8 m 243)then match strCloseStepModel m classes index with
    | CloseDone value=>Some value|CloseNext next=>strCloseModel fuel m classes next end
    else Some(W 0)
  end.
End AguaLFrontStrCloseCode.
