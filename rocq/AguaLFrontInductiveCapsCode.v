(** Exact original default capability layout: fifteen words, with sortZ kind
    one at offset seven and all other words zero. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontInductivePermanentConstants.
Import ListNotations X64Words AguaL AguaLFrontInductivePermanentConstants.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveCapsCode.
Definition indCapsWords:list word:=[W 0;W 0;W 0;W 0;W 0;W 0;W 0;W 1;W 0;W 0;W 0;W 0;W 0;W 0;W 0].
Definition indCapsBody:=permanentConstants 0 0 indCapsWords(Return[Const(W 0)]).
Definition exactIndCaps:=FunDecl 1 1 indCapsBody.
End AguaLFrontInductiveCapsCode.
