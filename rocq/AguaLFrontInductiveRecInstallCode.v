(** Exact original permanent recursor layout, retaining word arithmetic in
    argument positions until parser-derived metadata bounds are composed. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL.
Import ListNotations X64Words X64CompilerBin AguaL.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRecInstallCode.
Definition indRecTail:=Seq(Assign 5(Binary BAdd
 (Binary BAdd(Ld64 70(Binary BAdd(Var 0)(Const(W 8))))(Ld64 70(Binary BAdd(Var 0)(Const(W 7)))))
 (Ld64 70(Binary BAdd(Var 0)(Const(W 6))))))
 (Seq(St64 68(Binary BAdd(Var 1)(Const(W 5)))(Binary BAdd(Var 5)(Ld64 70(Binary BAdd(Var 0)(Const(W 5))))))
 (Seq(St64 68(Binary BAdd(Var 1)(Const(W 6)))(Var 5))
 (Seq(St64 68(Binary BAdd(Var 1)(Const(W 7)))(Var 3))
 (Seq(St64 68(Binary BAdd(Var 1)(Const(W 8)))(Var 4))(Return[Var 1]))))).
Definition indRecBody:=Seq(Call[1%nat]"dind_alloc"[Const(W 9)])
 (Seq(St64 68(Var 1)(Const(W 5)))
 (Seq(Call[3%nat;4%nat]"ind_rules"[Ld64 70(Binary BAdd(Var 0)(Const(W 9)));Ld64 70(Binary BAdd(Var 0)(Const(W 10)))])
 (Seq(Call[2%nat]"ind_cv"[Binary BAdd(Var 1)(Const(W 1));Ld64 70(Var 0);
 Ld64 70(Binary BAdd(Var 0)(Const(W 1)));Ld64 70(Binary BAdd(Var 0)(Const(W 2)))])indRecTail))).
Definition exactIndRec:=FunDecl 1 6 indRecBody.
Definition indRecTagged allocated values:=let ready:=setLocs allocated[1%nat]values in
 setHeap ready(set64(heap ready)(tier0 68)(locals ready 1)(W 5)).
End AguaLFrontInductiveRecInstallCode.
