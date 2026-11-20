(** Exact tags, selected function names and encoded handle bases for the
    three original binary expression branches. *)
From Stdlib Require Import Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaLArenaExprPackedUpdate AguaLFrontNodeBinRun.
Import X64Words AguaLArenaExprPackedUpdate AguaLFrontNodeBinRun.
Unset Implicit Arguments.
Module AguaLFrontPackedDispatch.
Definition packedSourceTag k:=match k with PApp=>W 10|PLam=>W 11|PForall=>W 12 end.
Definition packedConstructorName k (appName lamName forallName:string):=
 match k with PApp=>appName|PLam=>lamName|PForall=>forallName end.
Definition packedPersistentBase k:=match k with PApp=>W 1073741824|PLam=>W 335544320|PForall=>W 402653184 end.
Definition packedScratchBase k:=match k with PApp=>W 3221225472|PLam=>W 2483027968|PForall=>W 2550136832 end.
Theorem packed_constructor_selected k appName lamName forallName:
 nodeBinConstructor appName lamName forallName(packedSourceTag k)=packedConstructorName k appName lamName forallName.
Proof. destruct k;reflexivity. Qed.
End AguaLFrontPackedDispatch.
