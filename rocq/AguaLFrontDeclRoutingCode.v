(** Exact pinned ordinary declaration tag/value routing. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL.
Import ListNotations X64Words X64CompilerBin AguaL.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontDeclRoutingCode.
Definition declTagBody:=(AguaL.Seq (AguaL.Ite (AguaL.Compare AguaL.Eq (AguaL.Var 0%nat) (AguaL.Const (W 4%Z))) (AguaL.Return [(AguaL.Const (W 20%Z))]) AguaL.Skip) (AguaL.Seq (AguaL.Ite (AguaL.Compare AguaL.Eq (AguaL.Var 0%nat) (AguaL.Const (W 12%Z))) (AguaL.Return [(AguaL.Const (W 21%Z))]) AguaL.Skip) (AguaL.Seq (AguaL.Ite (AguaL.Compare AguaL.Eq (AguaL.Var 0%nat) (AguaL.Const (W 60%Z))) (AguaL.Return [(AguaL.Const (W 22%Z))]) AguaL.Skip) (AguaL.Seq (AguaL.Ite (AguaL.Compare AguaL.Eq (AguaL.Var 0%nat) (AguaL.Const (W 45%Z))) (AguaL.Return [(AguaL.Const (W 23%Z))]) AguaL.Skip) (AguaL.Return [(AguaL.Const (W 24%Z))]))))).
Definition exactDeclTag:=FunDecl 1%nat 1%nat declTagBody.
Definition declValueBody:=(AguaL.Seq (AguaL.Ite (AguaL.COr (AguaL.Compare AguaL.Eq (AguaL.Var 1%nat) (AguaL.Const (W 4%Z))) (AguaL.COr (AguaL.Compare AguaL.Eq (AguaL.Var 1%nat) (AguaL.Const (W 12%Z))) (AguaL.COr (AguaL.Compare AguaL.Eq (AguaL.Var 1%nat) (AguaL.Const (W 60%Z))) (AguaL.COr (AguaL.Compare AguaL.Eq (AguaL.Var 1%nat) (AguaL.Const (W 45%Z))) (AguaL.Compare AguaL.Eq (AguaL.Var 1%nat) (AguaL.Const (W 49%Z))))))) (AguaL.Seq (AguaL.Call [11%nat;4%nat;5%nat;6%nat;7%nat;8%nat;9%nat;10%nat] "rec_decl_obj" [(AguaL.Var 2%nat)]) (AguaL.Seq (AguaL.Call [3%nat] "decl_code" [(AguaL.Var 1%nat)]) (AguaL.Return [(AguaL.Var 11%nat);(AguaL.Var 3%nat);(AguaL.Var 4%nat);(AguaL.Var 5%nat);(AguaL.Var 6%nat);(AguaL.Var 7%nat);(AguaL.Var 8%nat);(AguaL.Var 9%nat);(AguaL.Var 10%nat)]))) AguaL.Skip) (AguaL.Seq (AguaL.Ite (AguaL.Compare AguaL.Eq (AguaL.Var 1%nat) (AguaL.Const (W 23%Z))) (AguaL.Seq (AguaL.Call [11%nat] "scan_ind_decl" [(AguaL.Var 2%nat)]) (AguaL.Return [(AguaL.Var 11%nat);(AguaL.Const (W 25%Z));(AguaL.Var 2%nat);(AguaL.Var 5%nat);(AguaL.Var 6%nat);(AguaL.Var 7%nat);(AguaL.Var 8%nat);(AguaL.Var 9%nat);(AguaL.Var 10%nat)])) AguaL.Skip) (AguaL.Return [(AguaL.Const (W 0%Z));(AguaL.Var 3%nat);(AguaL.Var 4%nat);(AguaL.Var 5%nat);(AguaL.Var 6%nat);(AguaL.Var 7%nat);(AguaL.Var 8%nat);(AguaL.Var 9%nat);(AguaL.Var 10%nat)]))).
Definition exactDeclValue:=FunDecl 11%nat 12%nat declValueBody.
End AguaLFrontDeclRoutingCode.
