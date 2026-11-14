(** The numeric-name source loop is the same indexed slot loop used by the
    other seven schemas. This closes its separately written direct switch. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanCursorResult ScanCursorObject
 ScanCursorKey ScanFastKey ScanCursorValue ScanCursorNumber ScanCursorObjectReaders ScanCursorNumName
 AguaLFrontSourceRecordSchemas.
Import ScanTypes ScanCursorResult AguaLFrontSourceRecordSchemas.
Unset Implicit Arguments.
Module AguaLFrontSourceNumericObject.
Theorem loop_spec:forall fuel b i want seen number pre,
 ScanCursorNumName.loopFuel fuel b i want seen number pre=
 ScanCursorObject.mapResult ScanCursorNumName.finish
  (ScanCursorObject.loopFuel numFields 3 fuel b i want seen(number,pre)).
Proof.
 induction fuel as[|fuel IH];intros b i want seen number pre;[reflexivity|].
 cbn[ScanCursorNumName.loopFuel ScanCursorObject.loopFuel];destruct(i<?List.length b);[|reflexivity].
 destruct(Scan.isWs(ScanCursor.byteAt b i));[apply IH|].
 destruct(ScanCursor.byteAt b i=?125);[destruct(want&&negb(seen=?0));[reflexivity|destruct(negb(Nat.land seen 3=?3));reflexivity]|].
 destruct(ScanCursor.byteAt b i=?44);[destruct want;[reflexivity|apply IH]|].
 destruct(ScanCursor.byteAt b i=?34);[|reflexivity].
 destruct want;cbn[negb];[|reflexivity].
 destruct(ScanCursorKey.keyEnd b(i+1)=?0);[reflexivity|].
 destruct(ScanCursorValue.valueAt b i(ScanCursorKey.keyEnd b(i+1))=?i);[reflexivity|].
 destruct(ScanFastKey.keyAt b i(ScanCursorKey.keyEnd b(i+1)-(i+1)));try reflexivity.
 all:cbn[numFields ScanCursorObject.mask ScanCursorObject.read ScanCursorObject.slotOf
  ScanCursorObjectReaders.natural ScanCursorObject.mapResult].
 all:unfold ScanCursorObjectReaders.natural;cbn zeta.
 all:repeat match goal with|-context[if ?test then _ else _]=>destruct test;cbn[ScanCursorObject.mapResult fst snd]end;
  try reflexivity;apply IH.
Qed.
Theorem generic b i:ScanCursorNumName.scanNumName b i=
 ScanCursorObject.mapResult ScanCursorNumName.finish(ScanCursorObject.scanObject numFields 3(0,0)b i).
Proof.
 unfold ScanCursorNumName.scanNumName,ScanCursorObject.scanObject.
 destruct(ScanCursor.byteAt b i=?123);[apply loop_spec|reflexivity].
Qed.
End AguaLFrontSourceNumericObject.
Print Assumptions AguaLFrontSourceNumericObject.generic.
