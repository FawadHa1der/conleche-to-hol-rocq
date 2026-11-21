(** Full seven-word permanent constructor meaning, including its rich CV
    and the exact source parameter and field cardinalities. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontInductiveCvMeaning.
Import X64Words AguaL AguaLArenaMemory AguaLFrontInductiveCvMeaning.
Open Scope Z_scope.
Module AguaLFrontInductiveCtorMeaning.
Definition PermanentCtorMeaning levels m q cv params fields:=
 readWord m(tier0 68)q=W 4 /\ PermanentCvMeaning levels m(add q(W 1))cv /\
 U(readWord m(tier0 68)(add q(W 5)))=Z.of_nat params /\
 U(readWord m(tier0 68)(add q(W 6)))=Z.of_nat fields.
End AguaLFrontInductiveCtorMeaning.
