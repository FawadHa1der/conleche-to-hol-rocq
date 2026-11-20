(** Exact universe-list interning: hash the actual word sequence, probe both
    physical tiers, and append with the passed fingerprint and computed metadata. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaGrowHash.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaGrowHash.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaUniverseListInternCode.
Definition universeListFindCall name tier := Call [4%nat;5%nat;6%nat;7%nat] name [Const tier;Var 0;Var 1;Var 2].
Definition universeListPushCall name tier := Call [5%nat] name [Const tier;Var 0;Var 1;Var 2;Var 6].
Definition universeListReturn base := Return [Binary BAdd (Const base) (Var 5)].
Definition universeListHit base := Ite (Compare Ne (Var 4) (Const (W 0))) (universeListReturn base) Skip.
Definition universeListOpen := Compare Ne (Ld64 1 (Const (W 1))) (Const (W 0)).
Definition universeListScratch findName pushName sb := Seq (universeListFindCall findName (W 1))
  (Seq (universeListHit sb) (Seq (universeListPushCall pushName (W 1)) (universeListReturn sb))).
Definition universeListInternHash hashName:=Call [2%nat] hashName [Var 0;Var 1].
Definition universeListInternTail findName pushName pb sb :=
  Seq (universeListFindCall findName (W 0)) (Seq (universeListHit pb)
    (Seq (Ite universeListOpen (universeListScratch findName pushName sb) Skip)
      (Seq (universeListPushCall pushName (W 0)) (universeListReturn pb)))).
Definition universeListInternBody hashName findName pushName pb sb :=
  Seq (universeListInternHash hashName) (universeListInternTail findName pushName pb sb).
Definition exactUniverseListIntern hashName findName pushName pb sb := FunDecl 2 8 (universeListInternBody hashName findName pushName pb sb).
End AguaLArenaUniverseListInternCode.
