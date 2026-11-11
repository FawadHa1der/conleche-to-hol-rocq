(** Exact original intern_zero/intern_nanon protocol, using real source calls. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaNullaryFind.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaNullaryFind.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNullaryInternCode.
Definition nullaryFindCall name tier := Call [2%nat;3%nat;4%nat;5%nat] name [Const tier;Var 0].
Definition nullaryPushCall name tier := Call [3%nat] name [Const tier;Var 4].
Definition nullaryReturn base := Return [Binary BAdd (Const base) (Var 3)].
Definition nullaryHit base := Ite (Compare Ne (Var 2) (Const (W 0))) (nullaryReturn base) Skip.
Definition nullaryOpen := Compare Ne (Ld64 1 (Const (W 1))) (Const (W 0)).
Definition nullaryScratch findName pushName :=
  Seq (nullaryFindCall findName (W 1))
    (Seq (nullaryHit (W 2147483648))
      (Seq (nullaryPushCall pushName (W 1)) (nullaryReturn (W 2147483648)))).
Definition nullaryInternBody findName pushName :=
  Seq (Assign 0 (Const nullaryHash))
    (Seq (nullaryFindCall findName (W 0))
      (Seq (nullaryHit (W 0))
        (Seq (Ite nullaryOpen (nullaryScratch findName pushName) Skip)
          (Seq (nullaryPushCall pushName (W 0)) (nullaryReturn (W 0)))))).
Definition exactNullaryIntern findName pushName := FunDecl 0 6 (nullaryInternBody findName pushName).
End AguaLArenaNullaryInternCode.
