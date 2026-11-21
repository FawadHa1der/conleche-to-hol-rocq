(** Exact pinned hints_val payload reader. Source validation and numeric
    sentinel handling remain explicit in its later interpretation. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontUtf8CharModel
 AguaLFrontSkipCode AguaLFrontKeyEndCode AguaLFrontValueAtCode AguaLFrontNumEndCode AguaLFrontReadNatValue.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontUtf8CharModel
 AguaLFrontSkipCode AguaLFrontKeyEndCode AguaLFrontValueAtCode AguaLFrontNumEndCode AguaLFrontReadNatValue.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontHintPayloadCode.
Definition hintPayloadBody:=(AguaL.Seq (AguaL.Ite (AguaL.Compare AguaL.Ule (AguaL.Len8 243%nat) (AguaL.Var 0%nat)) (AguaL.Return [(AguaL.Const (W 0%Z));(AguaL.Const (W 0%Z))]) AguaL.Skip) (AguaL.Seq (AguaL.Ite (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Var 0%nat)) (AguaL.Const (W 34%Z))) (AguaL.Seq (AguaL.Ite (AguaL.CAnd (AguaL.Compare AguaL.Ult (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 1%Z))) (AguaL.Len8 243%nat)) (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 1%Z)))) (AguaL.Const (W 97%Z)))) (AguaL.Return [(AguaL.Const (W 1%Z));(AguaL.Const (W 0%Z))]) AguaL.Skip) (AguaL.Return [(AguaL.Const (W 2%Z));(AguaL.Const (W 0%Z))])) AguaL.Skip) (AguaL.Seq (AguaL.Call [1%nat] "skip_ws" [(AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 1%Z)))]) (AguaL.Seq (AguaL.Ite (AguaL.Compare AguaL.Ule (AguaL.Len8 243%nat) (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 1%nat) (AguaL.Const (W 1%Z)))) (AguaL.Return [(AguaL.Const (W 0%Z));(AguaL.Const (W 0%Z))]) AguaL.Skip) (AguaL.Seq (AguaL.Call [2%nat] "key_end" [(AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 1%nat) (AguaL.Const (W 1%Z)))]) (AguaL.Seq (AguaL.Ite (AguaL.Compare AguaL.Ule (AguaL.Len8 243%nat) (AguaL.Var 2%nat)) (AguaL.Return [(AguaL.Const (W 0%Z));(AguaL.Const (W 0%Z))]) AguaL.Skip) (AguaL.Seq (AguaL.Call [3%nat] "value_at" [(AguaL.Var 1%nat);(AguaL.Var 2%nat)]) (AguaL.Seq (AguaL.Call [4%nat] "num_end" [(AguaL.Var 3%nat)]) (AguaL.Seq (AguaL.Call [4%nat] "read_nat" [(AguaL.Var 3%nat);(AguaL.Var 4%nat)]) (AguaL.Return [(AguaL.Const (W 3%Z));(AguaL.Var 4%nat)])))))))))).
Definition exactHintPayload:=FunDecl 1%nat 5%nat hintPayloadBody.
Definition hintPayloadValue m index:=
 if U(len8 m 243)<=?U index then[W 0;W 0]else
 if eqb(utf8InputByte m index)(W 34)then
  if (U(add index(W 1))<?U(len8 m 243))&&eqb(utf8InputByte m(add index(W 1)))(W 97)
  then[W 1;W 0]else[W 2;W 0]
 else let p:=skipValue m whitespaceClasses(add index(W 1))in
  if U(len8 m 243)<=?U(add p(W 1))then[W 0;W 0]else
  let ke:=keyEndValue m(add p(W 1))in
  if U(len8 m 243)<=?U ke then[W 0;W 0]else
  let v:=valueAtValue m p ke in[W 3;readNatValue m v(numEndValue m v)].
End AguaLFrontHintPayloadCode.
