(** Hoist name and expression tables carry full-width word payloads.
    The range clause is the intrinsic machine-word bound, not a32-bit
    frontend handle restriction. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoRelation AguaLFrontIdSparseRelation.
Import X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoRelation AguaLFrontIdSparseRelation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistMemoRelation.
Definition hoistNameSchema:=MemoSchema 76 (W 75).
Definition hoistSeenSchema:=MemoSchema 75 (W 73).
Definition hoistWordCodec:=frontIdCodec.
Definition HoistWordValue(_:mem)(stored value:word):=stored=value/\U value<wordModulus.
Definition HoistSparseRelation schema m f:=MemoRelation word word schema hoistWordCodec HoistWordValue m f.
Theorem payload m value:HoistWordValue m value value.
Proof. split;[reflexivity|exact(proj2(U_range value))]. Qed.
End AguaLHoistMemoRelation.
