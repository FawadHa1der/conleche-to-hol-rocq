(** Original one-word workspace append allocates first, then stores at the
    returned physical address and returns that same address. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL.
Import ListNotations X64Words AguaL.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveWorkPushCode.
Definition workPushBody array allocate:=Seq(Call[1]%nat allocate[Const(W 1)])
 (Seq(St64 array(Var 1)(Var 0))(Return[Var 1])).
Definition exactWorkPush array allocate:=FunDecl 1 2(workPushBody array allocate).
End AguaLFrontInductiveWorkPushCode.
