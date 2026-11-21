(** Exact original natural-list field reader, including parameter pointer
    retention, ignored all lists and the constructor-list allocation branch. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontInductiveFieldPutCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontInductiveFieldPutCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveNListCode.
Definition indNListBody:=(AguaL.Seq (AguaL.Call [5%nat;6%nat] "scan_nat_list" [(AguaL.Var 2%nat)]) (AguaL.Seq (AguaL.Ite (AguaL.Compare AguaL.Eq (AguaL.Var 3%nat) (AguaL.Const (W 3%Z))) (AguaL.Call [7%nat] "fld_put" [(AguaL.Var 0%nat);(AguaL.Var 1%nat);(AguaL.Var 4%nat);(AguaL.Var 2%nat)]) AguaL.Skip) (AguaL.Seq (AguaL.Ite (AguaL.Compare AguaL.Eq (AguaL.Var 3%nat) (AguaL.Const (W 5%Z))) (AguaL.Seq (AguaL.Call [7%nat;8%nat] "ifl_ids" [(AguaL.Var 2%nat)]) (AguaL.Seq (AguaL.Call [6%nat] "fld_put" [(AguaL.Var 0%nat);(AguaL.Var 1%nat);(AguaL.Var 4%nat);(AguaL.Var 7%nat)]) (AguaL.Call [6%nat] "fld_put" [(AguaL.Var 0%nat);(AguaL.Var 1%nat);(AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 4%nat) (AguaL.Const (W 1%Z)));(AguaL.Var 8%nat)]))) AguaL.Skip) (AguaL.Return [(AguaL.Var 5%nat)])))).
Definition exactIndNList:=FunDecl 5 9 indNListBody.
Definition indNListPointerMemory m kind base offset(keep:bool)start:=
 if keep then indFieldMemory m kind base offset start else m.
End AguaLFrontInductiveNListCode.
