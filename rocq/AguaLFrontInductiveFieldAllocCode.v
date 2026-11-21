(** Original field allocator chooses the list workspace for rules and the
    record workspace for every other inductive object kind. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontInductiveFieldPutCode.
Import ListNotations X64Words AguaL AguaLFrontInductiveFieldPutCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveFieldAllocCode.
Definition indFieldAllocBody recordsName listsName:=
 Seq(Ite(Compare Eq(Var 0)(Const(W 3)))
 (Seq(Call[2%nat]listsName[Var 1])(Return[Var 2]))Skip)
 (Seq(Call[2%nat]recordsName[Var 1])(Return[Var 2])).
Definition exactIndFieldAlloc recordsName listsName:=FunDecl 2 3(indFieldAllocBody recordsName listsName).
Definition indFieldAllocArray kind:=if eqb kind(W 3)then 71%nat else 70%nat.
Lemma ind_field_array_allocation kind:indFieldArray kind=tier0(indFieldAllocArray kind).
Proof.
 unfold indFieldArray,indFieldAllocArray,X64Words.eqb;change(U(W 3))with 3.
 destruct(U kind=?3);reflexivity.
Qed.
End AguaLFrontInductiveFieldAllocCode.
