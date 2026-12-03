(** Source-only draft: preserve erec_vg's original post-write read order. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words.
From ConLeche Require Import X64CompilerBin.
From ConLeche Require Import AguaL.
Import ListNotations X64Words X64CompilerBin AguaL.
Open Scope Z_scope.
Module AguaLErecVgCode.
Definition vgCopy offset := St64 136(Binary BAdd(Var 2)(Const(W offset)))
 (Ld64 136(Binary BAdd(Var 0)(Const(W offset)))).
Definition vgWrites := Seq(St64 136(Var 2)(Var 1))
 (Seq(vgCopy 1)(Seq(vgCopy 2)(Seq(vgCopy 3)(Seq(vgCopy 4)(Seq(vgCopy 5)(Return[Var 2])))))).
Definition vgBody allocName := Seq(Call[2%nat]allocName[Const(W 6)])vgWrites.
Definition vgFunction allocName := FunDecl 2 3(vgBody allocName).
End AguaLErecVgCode.
