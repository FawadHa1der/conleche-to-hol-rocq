(** The original dependency dispatcher clears the visited memo, reads the
    physical declaration tag, and selects ordinary fields or a stored block. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistDepsCode.
Definition fieldCall walkName offset:=Call[5%nat]walkName
 [Ld64 67(Binary BAdd(Var 2)(Const(W offset)));Var 1;Var 0;Var 3;Var 4;Var 5;Const(W 4000000000)].
Definition oneBody walkName:=Seq(fieldCall walkName 4)(Return[Var 5]).
Definition twoBody walkName:=Seq(fieldCall walkName 4)(Seq(fieldCall walkName 5)(Return[Var 5])).
Definition blockCall blockName:=Call[5%nat]blockName
 [Var 0;Var 1;Var 3;Var 4;Var 5;Ld64 67(Binary BAdd(Var 2)(Const(W 2)));
 Ld64 67(Binary BAdd(Var 2)(Const(W 3)));Const(W 0)].
Definition valueTag tag:=X64Words.eqb tag(W 2)||(X64Words.eqb tag(W 3)||X64Words.eqb tag(W 4)).
Definition valueCondition:=COr(Compare Eq(Var 7)(Const(W 2)))(COr(Compare Eq(Var 7)(Const(W 3)))(Compare Eq(Var 7)(Const(W 4)))).
Theorem value_eval s:evalC valueCondition s=Ok(valueTag(locals s 7)).
Proof.
 unfold valueCondition,valueTag;cbn[evalC evalE evalCmp bind].
 destruct(X64Words.eqb(locals s 7)(W 2)),(X64Words.eqb(locals s 7)(W 3)),(X64Words.eqb(locals s 7)(W 4));reflexivity.
Qed.
Definition dispatchBody walkName blockName:=
 Seq(Ite(Compare Eq(Var 7)(Const(W 1)))(oneBody walkName)Skip)
 (Seq(Ite valueCondition(twoBody walkName)Skip)
 (Seq(Ite(Compare Ne(Var 7)(Const(W 6)))(Return[Var 5])Skip)
 (Seq(blockCall blockName)(Return[Var 5])))).
Definition depsBody clearName walkName blockName:=Seq(Call[6%nat]clearName[])
 (Seq(Assign 7(Ld64 67(Var 2)))(dispatchBody walkName blockName)).
Definition exactDeps clearName walkName blockName:=FunDecl 6 8(depsBody clearName walkName blockName).
End AguaLHoistDepsCode.
