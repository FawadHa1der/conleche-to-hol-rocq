(** The permanent recursor record carries its exact tag, decoded CV, both
    unbounded source positions and the full ordered rule pointer/count layout. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaMemory AguaLFrontInductiveCvMeaning AguaLFrontInductivePermanentRuleVector.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontInductiveCvMeaning AguaLFrontInductivePermanentRuleVector.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRecMeaning.
Definition PermanentRecMeaning levels m q cv major minor rules:=
 readWord m(tier0 68)q=W 5/\PermanentCvMeaning levels m(add q(W 1))cv/\
 U(readWord m(tier0 68)(add q(W 5)))=Z.of_nat major/\
 U(readWord m(tier0 68)(add q(W 6)))=Z.of_nat minor/\
 exists base count,readWord m(tier0 68)(add q(W 7))=base/\readWord m(tier0 68)(add q(W 8))=count/\
 U count=Z.of_nat(List.length rules)/\PermanentRuleVector levels m base rules.
End AguaLFrontInductiveRecMeaning.
