(** Source-only draft of the exact erec_ci body in DeclStep.lean. The three
    nested calls retain their source order; all record fields are read at
    their original post-call positions. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words.
From ConLeche Require Import X64CompilerBin.
From ConLeche Require Import AguaL.
Import ListNotations X64Words X64CompilerBin AguaL.
Open Scope Z_scope.
Module AguaLErecCiCode.
Definition declAddress offset := Binary BAdd(Const(W offset))(Binary BMul(Const(W 8))(Var 0)).
Definition ciLoad offset := Ld64 67(declAddress offset).
Definition recordAddress offset := Binary BAdd(Var 6)(Const(W offset)).
Definition ciHint := Ite(Compare Eq(Var 7)(Const(W 1)))
 (St64 136(recordAddress 6)(Const(W 1)))
 (Ite(Compare Eq(Var 7)(Const(W 2)))
  (St64 136(recordAddress 6)(Const(W 0)))
  (St64 136(recordAddress 6)(Const(W 2)))).
Definition ciWrites :=
 Seq(St64 136(Var 6)(Var 1))
 (Seq(St64 136(recordAddress 1)(Binary BAnd(ciLoad 2)(Const(W 4294967295))))
 (Seq(St64 136(recordAddress 2)(Var 4))
 (Seq(St64 136(recordAddress 3)(Var 3))
 (Seq(St64 136(recordAddress 4)(Binary BAnd(ciLoad 5)(Const(W 4294967295))))
 (Seq(St64 136(recordAddress 5)(Binary BAnd(ciLoad 6)(Const(W 4294967295))))
 (Seq(Assign 7(ciLoad 7))
 (Seq ciHint
 (Seq(St64 136(recordAddress 7)(ciLoad 8))(Return[Var 6]))))))))).
Definition ciBody allocName copyName :=
 Seq(Assign 2(ciLoad 3))
 (Seq(Assign 3(ciLoad 4))
 (Seq(Call[4%nat]allocName[Var 3])
 (Seq(Call[5%nat]copyName[Var 4;Binary BAdd(Const(W 1))(Var 2);Var 3])
 (Seq(Call[6%nat]allocName[Const(W 8)])ciWrites)))).
Definition ciFunction allocName copyName := FunDecl 2 8(ciBody allocName copyName).
Definition ciEntry s index kind lo amount :=
 setLoc(setLoc(State(heap s)(localsInit[index;kind]))2 lo)3 amount.
End AguaLErecCiCode.
