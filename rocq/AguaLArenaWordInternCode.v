(** Exact original intern_bvar/intern_param protocol, retaining real find
    and push calls, the source FNV hash, and both storage tiers. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaGrowHash.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaGrowHash.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaWordInternCode.
Definition wordFindCall name tier := Call [3%nat;4%nat;5%nat;6%nat] name [Const tier;Var 0;Var 1].
Definition wordPushCall name tier := Call [4%nat] name [Const tier;Var 0;Var 5].
Definition wordReturn base := Return [Binary BAdd (Const base) (Var 4)].
Definition wordHit base := Ite (Compare Ne (Var 3) (Const (W 0))) (wordReturn base) Skip.
Definition wordOpen := Compare Ne (Ld64 1 (Const (W 1))) (Const (W 0)).
Definition wordScratch findName pushName sb := Seq (wordFindCall findName (W 1))
  (Seq (wordHit sb) (Seq (wordPushCall pushName (W 1)) (wordReturn sb))).
Definition wordInternBody findName pushName pb sb := Seq (Assign 1 (fnvWordExpr (Var 0)))
  (Seq (wordFindCall findName (W 0)) (Seq (wordHit pb)
    (Seq (Ite wordOpen (wordScratch findName pushName sb) Skip)
      (Seq (wordPushCall pushName (W 0)) (wordReturn pb))))).
Definition exactWordIntern findName pushName pb sb := FunDecl 1 7 (wordInternBody findName pushName pb sb).
End AguaLArenaWordInternCode.
