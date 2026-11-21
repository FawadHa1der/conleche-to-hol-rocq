(** Exact pinned declaration payload reader. The typed validator and this
    second payload extraction pass are kept distinct. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL X64CompilerBin.
Import ListNotations X64Words AguaL X64CompilerBin.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLFrontDeclObjectPayloadCode.
Definition declObjectPayloadIteration:=(AguaL.Seq (AguaL.Call [9%nat;10%nat;1%nat;11%nat;12%nat] "next_member" [(AguaL.Var 0%nat);(AguaL.Var 1%nat)]) (AguaL.Seq (AguaL.Ite (AguaL.Compare AguaL.Eq (AguaL.Var 9%nat) (AguaL.Const (W 0%Z))) (AguaL.Return [(AguaL.Const (W 0%Z));(AguaL.Const (W 0%Z));(AguaL.Const (W 0%Z));(AguaL.Const (W 0%Z));(AguaL.Const (W 0%Z));(AguaL.Const (W 0%Z));(AguaL.Const (W 0%Z));(AguaL.Const (W 0%Z))]) AguaL.Skip) (AguaL.Seq (AguaL.Ite (AguaL.Compare AguaL.Eq (AguaL.Var 9%nat) (AguaL.Const (W 1%Z))) (AguaL.Return [(AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 10%nat) (AguaL.Const (W 1%Z)));(AguaL.Var 2%nat);(AguaL.Var 3%nat);(AguaL.Var 4%nat);(AguaL.Var 5%nat);(AguaL.Var 6%nat);(AguaL.Var 7%nat);(AguaL.Var 8%nat)]) AguaL.Skip) (AguaL.Seq (AguaL.Call [13%nat;2%nat;3%nat;4%nat;5%nat;6%nat;7%nat;8%nat] "d_member" [(AguaL.Var 10%nat);(AguaL.Var 11%nat);(AguaL.Var 12%nat);(AguaL.Var 2%nat);(AguaL.Var 3%nat);(AguaL.Var 4%nat);(AguaL.Var 5%nat);(AguaL.Var 6%nat);(AguaL.Var 7%nat);(AguaL.Var 8%nat)]) (AguaL.Seq (AguaL.Ite (AguaL.Compare AguaL.Ule (AguaL.Var 13%nat) (AguaL.Var 10%nat)) (AguaL.Return [(AguaL.Const (W 0%Z));(AguaL.Const (W 0%Z));(AguaL.Const (W 0%Z));(AguaL.Const (W 0%Z));(AguaL.Const (W 0%Z));(AguaL.Const (W 0%Z));(AguaL.Const (W 0%Z));(AguaL.Const (W 0%Z))]) AguaL.Skip) (AguaL.Seq (AguaL.Assign 0%nat (AguaL.Var 13%nat)) (AguaL.Assign 1%nat (AguaL.Const (W 0%Z))))))))).
Definition declObjectPayloadLoop:=While((AguaL.Compare AguaL.Eq (AguaL.Const (W 0%Z)) (AguaL.Const (W 0%Z))))declObjectPayloadIteration.
Definition declObjectPayloadBody:=(AguaL.Seq (AguaL.Assign 0%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 1%Z)))) (AguaL.Seq (AguaL.Assign 1%nat (AguaL.Const (W 1%Z))) (AguaL.Seq (AguaL.Assign 6%nat (AguaL.Const (W 3%Z))) (AguaL.Seq declObjectPayloadLoop (AguaL.Return [(AguaL.Const (W 0%Z));(AguaL.Const (W 0%Z));(AguaL.Const (W 0%Z));(AguaL.Const (W 0%Z));(AguaL.Const (W 0%Z));(AguaL.Const (W 0%Z));(AguaL.Const (W 0%Z));(AguaL.Const (W 0%Z))]))))).
Definition exactDeclObjectPayload:=FunDecl 1%nat 14%nat declObjectPayloadBody.
End AguaLFrontDeclObjectPayloadCode.
