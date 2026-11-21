(** Exact original numeric field reader, including the long-number
    sentinel rejection and optional-field presence bit storage. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontInductiveFieldPutCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontInductiveFieldPutCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveNumCode.
Definition indNumBody:=(AguaL.Seq (AguaL.Call [6%nat] "slot_nat" [(AguaL.Var 2%nat);(AguaL.Var 3%nat)]) (AguaL.Seq (AguaL.Call [7%nat] "read_nat" [(AguaL.Var 3%nat);(AguaL.Var 6%nat)]) (AguaL.Seq (AguaL.Ite (AguaL.Compare AguaL.Eq (AguaL.Var 7%nat) (AguaL.Const (W 18446744073709551615%Z))) (AguaL.Stop (AguaL.Const (W 580%Z))) AguaL.Skip) (AguaL.Seq (AguaL.Ite (AguaL.Compare AguaL.Eq (AguaL.Var 4%nat) (AguaL.Const (W 6%Z))) (AguaL.Seq (AguaL.Call [8%nat] "fld_put" [(AguaL.Var 0%nat);(AguaL.Var 1%nat);(AguaL.Var 5%nat);(AguaL.Const (W 1%Z))]) (AguaL.Assign 5%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 5%nat) (AguaL.Const (W 1%Z))))) AguaL.Skip) (AguaL.Seq (AguaL.Call [8%nat] "fld_put" [(AguaL.Var 0%nat);(AguaL.Var 1%nat);(AguaL.Var 5%nat);(AguaL.Var 7%nat)]) (AguaL.Return [(AguaL.Var 6%nat)])))))).
Definition exactIndNum:=FunDecl 6 9 indNumBody.
Definition indNumPrefix m kind base reader offset:=if eqb reader(W 6)then indFieldMemory m kind base offset(W 1)else m.
Definition indNumOffset reader offset:=if eqb reader(W 6)then add offset(W 1)else offset.
Definition indNumMemory m kind base reader offset value:=
 indFieldMemory(indNumPrefix m kind base reader offset)kind base(indNumOffset reader offset)value.
End AguaLFrontInductiveNumCode.
