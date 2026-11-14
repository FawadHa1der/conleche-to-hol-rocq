(** Exact inline numeric-reader shape used by Fast's object slots. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursorResult ScanCursorNumber ScanCursorWord ScanCursorNatList ScanCursorObject.
Import ListNotations ScanTypes ScanCursorResult.
Unset Implicit Arguments.
Module ScanCursorObjectReaders.
Definition natural(b:Bytes)(i:nat):Result nat:=
 let e:=ScanCursorNumber.numEnd b i in
 if e=?i then Failure expectedNat i else Success(ScanCursorWord.readNatAt b i e)e.
Theorem natural_refines:forall b i,erase b(natural b i)=Scan.naiveNat(skipn i b).
Proof.
 intros b i;unfold natural;destruct(ScanCursorNumber.numEnd b i=?i)eqn:empty.
 - apply Nat.eqb_eq in empty;rewrite ScanCursorNatList.number_failed by assumption;reflexivity.
 - apply Nat.eqb_neq in empty;rewrite ScanCursorNatList.number_success by assumption;reflexivity.
Qed.
Definition slotDrop{State A}(bit:nat)(scan:Bytes->nat->Result A):ScanCursorObject.Slot State:=
 ScanCursorObject.slotOf bit scan(fun _ state=>state).
Theorem slotDrop_refines:forall State A bit scan old,
 (forall b i,erase b(scan b i)=old(skipn i b))->forall b i state,
 erase b(ScanCursorObject.read(@slotDrop State A bit scan)b i state)=
 Scan.slotRead(Scan.slotDrop bit old)(skipn i b)state.
Proof. intros;apply ScanCursorObject.slotOf_refines;assumption. Qed.
End ScanCursorObjectReaders.
Print Assumptions ScanCursorObjectReaders.natural_refines.
