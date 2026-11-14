(** Actual Fast boolean literal switch with USize result additions. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursorLiteral ScanCursorResult.
Import ListNotations ScanTypes ScanCursorResult.
Unset Implicit Arguments.
Module ScanCursorBoolWord.
Definition scanBool(width:nat)(b:Bytes)(i:nat):Result bool:=
 if ScanCursorLiteral.matchLit b i(bytes "true")0 then Success true((i+4)mod width)
 else if ScanCursorLiteral.matchLit b i(bytes "false")0 then Success false((i+5)mod width)
 else Failure expectedBool i.
Theorem refines:forall width b i,List.length b<width->scanBool width b i=ScanCursorResult.scanBool b i.
Proof.
 intros width b i size;unfold scanBool,ScanCursorResult.scanBool.
 destruct(ScanCursorLiteral.matchLit b i(bytes "true")0)eqn:yes.
 - assert(run:ScanCursorResult.scanBool b i=Success true(i+4)).
   { unfold ScanCursorResult.scanBool;rewrite yes;reflexivity. }
   pose proof(ScanCursorResult.scanBool_bounds b i true(i+4)run);rewrite Nat.mod_small by lia;reflexivity.
 - destruct(ScanCursorLiteral.matchLit b i(bytes "false")0)eqn:no;[|reflexivity].
   assert(run:ScanCursorResult.scanBool b i=Success false(i+5)).
   { unfold ScanCursorResult.scanBool;rewrite yes,no;reflexivity. }
   pose proof(ScanCursorResult.scanBool_bounds b i false(i+5)run);rewrite Nat.mod_small by lia;reflexivity.
Qed.
Theorem list_refines:forall width b i,List.length b<width->
 erase b(scanBool width b i)=Scan.naiveBool(skipn i b).
Proof. intros;rewrite refines by assumption;apply ScanCursorResult.scanBool_refines. Qed.
End ScanCursorBoolWord.
Print Assumptions ScanCursorBoolWord.list_refines.
