(** Exact pinned enclosing declaration payload line extractor. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL.
Import ListNotations X64Words X64CompilerBin AguaL.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLFrontDeclLineCode.
Definition declLineIteration:=(AguaL.Seq (AguaL.Call [10%nat;11%nat;1%nat;12%nat;13%nat] "next_member" [(AguaL.Var 0%nat);(AguaL.Var 1%nat)]) (AguaL.Seq (AguaL.Ite (AguaL.Compare AguaL.Eq (AguaL.Var 10%nat) (AguaL.Const (W 0%Z))) (AguaL.Return [(AguaL.Const (W 0%Z));(AguaL.Const (W 0%Z));(AguaL.Const (W 0%Z));(AguaL.Const (W 0%Z));(AguaL.Const (W 0%Z));(AguaL.Const (W 0%Z));(AguaL.Const (W 0%Z));(AguaL.Const (W 0%Z))]) AguaL.Skip) (AguaL.Seq (AguaL.Ite (AguaL.Compare AguaL.Eq (AguaL.Var 10%nat) (AguaL.Const (W 1%Z))) (AguaL.Return [(AguaL.Var 2%nat);(AguaL.Var 3%nat);(AguaL.Var 4%nat);(AguaL.Var 5%nat);(AguaL.Var 6%nat);(AguaL.Var 7%nat);(AguaL.Var 8%nat);(AguaL.Var 9%nat)]) AguaL.Skip) (AguaL.Seq (AguaL.Call [14%nat;2%nat;3%nat;4%nat;5%nat;6%nat;7%nat;8%nat;9%nat] "decl_val" [(AguaL.Var 11%nat);(AguaL.Var 12%nat);(AguaL.Var 13%nat);(AguaL.Var 2%nat);(AguaL.Var 3%nat);(AguaL.Var 4%nat);(AguaL.Var 5%nat);(AguaL.Var 6%nat);(AguaL.Var 7%nat);(AguaL.Var 8%nat);(AguaL.Var 9%nat)]) (AguaL.Seq (AguaL.Ite (AguaL.Compare AguaL.Ule (AguaL.Var 14%nat) (AguaL.Var 11%nat)) (AguaL.Return [(AguaL.Const (W 0%Z));(AguaL.Const (W 0%Z));(AguaL.Const (W 0%Z));(AguaL.Const (W 0%Z));(AguaL.Const (W 0%Z));(AguaL.Const (W 0%Z));(AguaL.Const (W 0%Z));(AguaL.Const (W 0%Z))]) AguaL.Skip) (AguaL.Seq (AguaL.Assign 0%nat (AguaL.Var 14%nat)) (AguaL.Assign 1%nat (AguaL.Const (W 0%Z))))))))).
Definition declLineLoop:=While(Compare Eq(Const(W 0))(Const(W 0)))declLineIteration.
Definition declLineBody:=(AguaL.Seq (AguaL.Assign 1%nat (AguaL.Const (W 1%Z))) (AguaL.Seq declLineLoop (AguaL.Return [(AguaL.Const (W 0%Z));(AguaL.Const (W 0%Z));(AguaL.Const (W 0%Z));(AguaL.Const (W 0%Z));(AguaL.Const (W 0%Z));(AguaL.Const (W 0%Z));(AguaL.Const (W 0%Z));(AguaL.Const (W 0%Z))]))).
Definition exactDeclLine:=FunDecl 1 15 declLineBody.
Definition declLineCurrent s:=[locals s 2;locals s 3;locals s 4;locals s 5;locals s 6;locals s 7;locals s 8;locals s 9].
End AguaLFrontDeclLineCode.
