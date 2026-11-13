(** Exact string-name interning: hash the actual pool, add the prefix FNV
    step, probe persistent then scratch, and append with the passed hash. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaGrowHash.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaGrowHash.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaStringInternCode.
Definition stringFindCall name tier := Call [5%nat;6%nat;7%nat;8%nat] name [Const tier;Var 0;Var 1;Var 2;Var 3].
Definition stringPushCall name tier := Call [6%nat] name [Const tier;Var 0;Var 1;Var 2;Var 3;Var 7].
Definition stringReturn base := Return [Binary BAdd (Const base) (Var 6)].
Definition stringHit base := Ite (Compare Ne (Var 5) (Const (W 0))) (stringReturn base) Skip.
Definition stringOpen := Compare Ne (Ld64 1 (Const (W 1))) (Const (W 0)).
Definition stringScratch findName pushName sb := Seq (stringFindCall findName (W 1))
  (Seq (stringHit sb) (Seq (stringPushCall pushName (W 1)) (stringReturn sb))).
Definition stringInternHash hashName := Seq (Call [3%nat] hashName [Var 1;Var 2])
  (Assign 3 (Binary BMul (Binary BXor (Var 3) (Var 0)) (Const fnvPrime))).
Definition stringInternTail findName pushName pb sb :=
  Seq (stringFindCall findName (W 0)) (Seq (stringHit pb)
    (Seq (Ite stringOpen (stringScratch findName pushName sb) Skip)
      (Seq (stringPushCall pushName (W 0)) (stringReturn pb)))).
Definition stringInternBody hashName findName pushName pb sb :=
  Seq (stringInternHash hashName) (stringInternTail findName pushName pb sb).
Definition exactStringIntern hashName findName pushName pb sb := FunDecl 3 9 (stringInternBody hashName findName pushName pb sb).
End AguaLArenaStringInternCode.
