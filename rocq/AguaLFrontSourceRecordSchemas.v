(** Discharge the local record endpoint interface for every actual name and
    expression schema. These are the source's checked readers, including
    validation-only binder information, names and nondep fields. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import ScanTypes Scan ScanCursorObject ScanCursorObjectReaders
 ScanCursorAppExpr ScanCursorLamExpr ScanCursorForallExpr ScanCursorLetExpr ScanCursorConstExpr
 ScanCursorProjExpr ScanCursorStrName AguaLFrontSourceRecordEndpoint AguaLFrontSourceRecordReaders
 AguaLFrontSourceSubEnd.
Import ScanTypes ScanCursorObject AguaLFrontSourceRecordEndpoint AguaLFrontSourceRecordReaders
 AguaLFrontSourceSubEnd.
Unset Implicit Arguments.
Module AguaLFrontSourceRecordSchemas.
Ltac schema :=
 let key:=fresh "key" in intro key;destruct key;
 first[reflexivity|split;[reflexivity|split;[discriminate|]]];
 let Before:=fresh "Before" in intros ? ? ? Before;cbn[subEnd];
 unfold ScanCursorObjectReaders.slotDrop;rewrite slot_endpoint;
 first[apply number_reader;exact Before|apply binder_reader|reflexivity].
Theorem application m:SlotEndpoints ScanCursorAppExpr.fields m kApp.
Proof. unfold SlotEndpoints;schema. Qed.
Theorem lambda m:SlotEndpoints ScanCursorLamExpr.fields m kLam.
Proof. unfold SlotEndpoints;schema. Qed.
Theorem forall_expression m:SlotEndpoints ScanCursorForallExpr.fields m kForallE.
Proof. unfold SlotEndpoints;schema. Qed.
Theorem let_expression m:SlotEndpoints ScanCursorLetExpr.fields m kLetE.
Proof. unfold SlotEndpoints;schema. Qed.
Theorem constant m:SlotEndpoints ScanCursorConstExpr.fields m kConst.
Proof. unfold SlotEndpoints;schema. Qed.
Theorem projection m:SlotEndpoints ScanCursorProjExpr.fields m kProj.
Proof. unfold SlotEndpoints;schema. Qed.
Theorem string_name m:SlotEndpoints ScanCursorStrName.fields m kStr.
Proof. unfold SlotEndpoints;schema. Qed.
Definition numFields key:option(Slot(nat*nat)):=match key with
 |kI=>Some(slotOf 1 ScanCursorObjectReaders.natural(fun x st=>(x,snd st)))
 |kPre=>Some(slotOf 2 ScanCursorObjectReaders.natural(fun x st=>(fst st,x)))
 |_=>None end.
Theorem numeric_name m:SlotEndpoints numFields m kNum.
Proof. unfold SlotEndpoints;schema. Qed.
Theorem num_fields_refine:FieldsRefine numFields Scan.numNameFields.
Proof.
 intro key;destruct key;cbn[numFields Scan.numNameFields];try exact I.
 all:split;[reflexivity|intros;apply slotOf_refines;apply ScanCursorObjectReaders.natural_refines].
Qed.
End AguaLFrontSourceRecordSchemas.
Print Assumptions AguaLFrontSourceRecordSchemas.application.
Print Assumptions AguaLFrontSourceRecordSchemas.numeric_name.
