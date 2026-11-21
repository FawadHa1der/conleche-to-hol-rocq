(** Exact original decimal-chunk and multiply/add limb function bodies used
    by nat_dec. Local indices and pool addressing are preserved verbatim. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL.
Import ListNotations X64Words X64CompilerBin AguaL.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNatLiteralArithmeticCode.
Definition decChunkIteration:=Seq
 (Assign 2(Binary BAdd(Binary BMul(Var 2)(Const(W 10)))
 (Binary BAnd(Binary BSub(Ld8 243(Binary BAdd(Var 0)(Var 4)))(Const(W 48)))(Const(W 255)))))
 (Seq(Assign 3(Binary BMul(Var 3)(Const(W 10))))(Assign 4(Binary BAdd(Var 4)(Const(W 1))))).
Definition decChunkLoop:=While(Compare Ult(Var 4)(Var 1))decChunkIteration.
Definition exactDecChunk:=FunDecl 2 5(Seq(Assign 3(Const(W 1)))(Seq decChunkLoop(Return[Var 2;Var 3]))).
Definition natMadIteration:=Seq
 (Assign 5(Ld64T 0(Binary BShr(Binary BAdd(Var 0)(Var 4))(Const(W 40)))
 (Binary BAnd(Binary BAdd(Var 0)(Var 4))(Const(W 1099511627775)))))
 (Seq(Assign 6(Binary BAdd(Binary BMul(Var 5)(Var 2))(Var 3)))
 (Seq(Assign 3(Binary BAdd(Binary BMulHi(Var 5)(Var 2))(CmpW Ult(Var 6)(Var 3))))
 (Seq(St64T 0(Var 7)(Binary BAdd(Var 8)(Var 4))(Var 6))
 (Assign 4(Binary BAdd(Var 4)(Const(W 1))))))).
Definition natMadLoop:=While(Compare Ult(Var 4)(Var 1))natMadIteration.
Definition exactNatMad:=FunDecl 4 9
 (Seq(Assign 7(Binary BShr(Var 0)(Const(W 40))))
 (Seq(Assign 8(Binary BAnd(Var 0)(Const(W 1099511627775))))
 (Seq natMadLoop(Return[Var 3])))).
End AguaLFrontNatLiteralArithmeticCode.
