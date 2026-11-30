(** Every physical expression handle in a validator vector has concrete
    source expression readback, including its stored names and universes. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontDeclRowMeaning.
Import X64Words AguaL AguaLArenaMemory AguaLFrontDeclRowMeaning.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveExprVector.
Definition ExprVector levels m base values:=forall index value,nth_error values index=Some value->
 FullExpressionReadback levels m(readWord m(tier0 71)(add base(W(Z.of_nat index))))value.
End AguaLFrontInductiveExprVector.
