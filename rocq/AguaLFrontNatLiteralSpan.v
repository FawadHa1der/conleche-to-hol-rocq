(** Natural literals retain the exact validated source digit interval.
    This relation remains meaningful even when read_nat returns NONE. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList ScanCursorQuotedNat ScanCursorResult.
Import X64Words AguaL AguaLFrontInputList ScanCursorResult.
Unset Implicit Arguments.
Module AguaLFrontNatLiteralSpan.
Definition NatLiteralSpan m first last value:=exists start ending,
 ScanCursorQuotedNat.scanQuotedNat(frontInput m)start=Success value ending /\
 first=add(W(Z.of_nat start))(W 1) /\last=sub(W(Z.of_nat ending))(W 1).
End AguaLFrontNatLiteralSpan.
