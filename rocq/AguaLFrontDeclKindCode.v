(** Exact original declaration kind/safety/hint dispatch, including every
    original public abort code and rejected metadata branch. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL.
Import ListNotations X64Words AguaL.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontDeclKindCode.
Definition declKindBody:=(AguaL.Seq (AguaL.Ite (AguaL.Compare AguaL.Eq (AguaL.Var 0%nat) (AguaL.Const (W 20%Z))) (AguaL.Seq (AguaL.Ite (AguaL.Compare AguaL.Ne (AguaL.Var 3%nat) (AguaL.Const (W 0%Z))) (AguaL.Seq (AguaL.Ite (AguaL.Compare AguaL.Eq (AguaL.Var 3%nat) (AguaL.Const (W 1%Z))) (AguaL.Stop (AguaL.Const (W 106%Z))) AguaL.Skip) (AguaL.Stop (AguaL.Const (W 0%Z)))) AguaL.Skip) (AguaL.Return [(AguaL.Const (W 1%Z));(AguaL.Const (W 0%Z))])) AguaL.Skip) (AguaL.Seq (AguaL.Ite (AguaL.Compare AguaL.Eq (AguaL.Var 0%nat) (AguaL.Const (W 21%Z))) (AguaL.Seq (AguaL.Ite (AguaL.Compare AguaL.Ne (AguaL.Var 3%nat) (AguaL.Const (W 1%Z))) (AguaL.Seq (AguaL.Ite (AguaL.Compare AguaL.Eq (AguaL.Var 3%nat) (AguaL.Const (W 2%Z))) (AguaL.Stop (AguaL.Const (W 584%Z))) AguaL.Skip) (AguaL.Seq (AguaL.Ite (AguaL.Compare AguaL.Eq (AguaL.Var 3%nat) (AguaL.Const (W 0%Z))) (AguaL.Stop (AguaL.Const (W 10%Z))) AguaL.Skip) (AguaL.Stop (AguaL.Const (W 0%Z))))) AguaL.Skip) (AguaL.Seq (AguaL.Ite (AguaL.COr (AguaL.Compare AguaL.Eq (AguaL.Var 1%nat) (AguaL.Const (W 0%Z))) (AguaL.Compare AguaL.Ult (AguaL.Const (W 3%Z)) (AguaL.Var 1%nat))) (AguaL.Stop (AguaL.Const (W 0%Z))) AguaL.Skip) (AguaL.Seq (AguaL.Ite (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Var 1%nat) (AguaL.Const (W 3%Z))) (AguaL.Compare AguaL.Eq (AguaL.Var 2%nat) (AguaL.Const (W 18446744073709551615%Z)))) (AguaL.Stop (AguaL.Const (W 0%Z))) AguaL.Skip) (AguaL.Return [(AguaL.Const (W 2%Z));(AguaL.Var 1%nat)])))) AguaL.Skip) (AguaL.Seq (AguaL.Ite (AguaL.Compare AguaL.Eq (AguaL.Var 0%nat) (AguaL.Const (W 22%Z))) (AguaL.Return [(AguaL.Const (W 3%Z));(AguaL.Const (W 0%Z))]) AguaL.Skip) (AguaL.Seq (AguaL.Ite (AguaL.Compare AguaL.Eq (AguaL.Var 0%nat) (AguaL.Const (W 23%Z))) (AguaL.Seq (AguaL.Ite (AguaL.Compare AguaL.Ne (AguaL.Var 3%nat) (AguaL.Const (W 0%Z))) (AguaL.Seq (AguaL.Ite (AguaL.Compare AguaL.Eq (AguaL.Var 3%nat) (AguaL.Const (W 1%Z))) (AguaL.Stop (AguaL.Const (W 114%Z))) AguaL.Skip) (AguaL.Stop (AguaL.Const (W 0%Z)))) AguaL.Skip) (AguaL.Return [(AguaL.Const (W 4%Z));(AguaL.Const (W 0%Z))])) AguaL.Skip) (AguaL.Seq (AguaL.Ite (AguaL.Compare AguaL.Eq (AguaL.Var 0%nat) (AguaL.Const (W 24%Z))) (AguaL.Seq (AguaL.Ite (AguaL.Compare AguaL.Eq (AguaL.Var 3%nat) (AguaL.Const (W 5%Z))) (AguaL.Stop (AguaL.Const (W 584%Z))) AguaL.Skip) (AguaL.Seq (AguaL.Ite (AguaL.COr (AguaL.Compare AguaL.Eq (AguaL.Var 3%nat) (AguaL.Const (W 0%Z))) (AguaL.Compare AguaL.Ult (AguaL.Const (W 4%Z)) (AguaL.Var 3%nat))) (AguaL.Stop (AguaL.Const (W 0%Z))) AguaL.Skip) (AguaL.Return [(AguaL.Const (W 5%Z));(AguaL.Var 3%nat)]))) AguaL.Skip) (AguaL.Stop (AguaL.Const (W 0%Z)))))))).
Definition exactDeclKind:=FunDecl 4 4 declKindBody.
Definition declKindValues(tag hint height flags:word):result(list word):=
 if U tag=?20 then
   if negb(U flags=?0)then if U flags=?1 then Error(Aborted(W 106))else Error(Aborted(W 0))else Ok[W 1;W 0]
 else if U tag=?21 then
   if negb(U flags=?1)then if U flags=?2 then Error(Aborted(W 584))else if U flags=?0 then Error(Aborted(W 10))else Error(Aborted(W 0))else
   if (U hint=?0)||(3<?U hint)then Error(Aborted(W 0))else
   if (U hint=?3)&&(U height=?18446744073709551615)then Error(Aborted(W 0))else Ok[W 2;hint]
 else if U tag=?22 then Ok[W 3;W 0]
 else if U tag=?23 then
   if negb(U flags=?0)then if U flags=?1 then Error(Aborted(W 114))else Error(Aborted(W 0))else Ok[W 4;W 0]
 else if U tag=?24 then
   if U flags=?5 then Error(Aborted(W 584))else
   if (U flags=?0)||(4<?U flags)then Error(Aborted(W 0))else Ok[W 5;flags]
 else Error(Aborted(W 0)).
End AguaLFrontDeclKindCode.
