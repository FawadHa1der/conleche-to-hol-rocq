(** Exact original eight-field declaration-row append, including count and
    capacity guards. The caller state and unrelated arrays are not implicit. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL.
Import ListNotations X64Words AguaL.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontDeclPushCode.
Definition declPushBody:=(AguaL.Seq (AguaL.Ite (AguaL.Compare AguaL.Eq (AguaL.Len64 67%nat) (AguaL.Const (W 0%Z))) (AguaL.Stop (AguaL.Const (W 0%Z))) AguaL.Skip) (AguaL.Seq (AguaL.Assign 8%nat (AguaL.Ld64 67%nat (AguaL.Const (W 0%Z)))) (AguaL.Seq (AguaL.Ite (AguaL.Compare AguaL.Ule (AguaL.Const (W 1152921504606846976%Z)) (AguaL.Var 8%nat)) (AguaL.Stop (AguaL.Const (W 564%Z))) AguaL.Skip) (AguaL.Seq (AguaL.Assign 9%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Const (W 1%Z)) (AguaL.Binary X64CompilerBin.BMul (AguaL.Var 8%nat) (AguaL.Const (W 8%Z))))) (AguaL.Seq (AguaL.Ite (AguaL.Compare AguaL.Ult (AguaL.Len64 67%nat) (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 9%nat) (AguaL.Const (W 8%Z)))) (AguaL.Stop (AguaL.Const (W 556%Z))) AguaL.Skip) (AguaL.Seq (AguaL.St64 67%nat (AguaL.Var 9%nat) (AguaL.Var 0%nat)) (AguaL.Seq (AguaL.St64 67%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 9%nat) (AguaL.Const (W 1%Z))) (AguaL.Var 1%nat)) (AguaL.Seq (AguaL.St64 67%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 9%nat) (AguaL.Const (W 2%Z))) (AguaL.Var 2%nat)) (AguaL.Seq (AguaL.St64 67%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 9%nat) (AguaL.Const (W 3%Z))) (AguaL.Var 3%nat)) (AguaL.Seq (AguaL.St64 67%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 9%nat) (AguaL.Const (W 4%Z))) (AguaL.Var 4%nat)) (AguaL.Seq (AguaL.St64 67%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 9%nat) (AguaL.Const (W 5%Z))) (AguaL.Var 5%nat)) (AguaL.Seq (AguaL.St64 67%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 9%nat) (AguaL.Const (W 6%Z))) (AguaL.Var 6%nat)) (AguaL.Seq (AguaL.St64 67%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 9%nat) (AguaL.Const (W 7%Z))) (AguaL.Var 7%nat)) (AguaL.Seq (AguaL.St64 67%nat (AguaL.Const (W 0%Z)) (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 8%nat) (AguaL.Const (W 1%Z)))) (AguaL.Return [(AguaL.Const (W 0%Z))]))))))))))))))).
Definition exactDeclPush:=FunDecl 8 10 declPushBody.
Definition declRowBase count:=add(W 1)(mul count(W 8)).
Definition declPushMemory m count kind name paramsStart paramsCount ty value hint height:=
 let base:=declRowBase count in
 let m:=set64 m(tier0 67) base kind in
 let m:=set64 m(tier0 67)(add base(W 1))name in
 let m:=set64 m(tier0 67)(add base(W 2))paramsStart in
 let m:=set64 m(tier0 67)(add base(W 3))paramsCount in
 let m:=set64 m(tier0 67)(add base(W 4))ty in
 let m:=set64 m(tier0 67)(add base(W 5))value in
 let m:=set64 m(tier0 67)(add base(W 6))hint in
 let m:=set64 m(tier0 67)(add base(W 7))height in
 set64 m(tier0 67)(W 0)(add count(W 1)).
End AguaLFrontDeclPushCode.
