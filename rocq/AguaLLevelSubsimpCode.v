(** The exact original substitution followed by normalization entry point. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL.
Import ListNotations X64Words AguaL.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLLevelSubsimpCode.
Definition levelSubsimpNormalize:=Seq(Call[3%nat]"lv_simp"[Var 3])(Return[Var 3]).
Definition levelSubsimpBody:=Seq(Call[3%nat]"lv_subst"[Var 0;Var 1;Var 2])levelSubsimpNormalize.
Definition exactLevelSubsimp:=FunDecl 3 4 levelSubsimpBody.
End AguaLLevelSubsimpCode.
