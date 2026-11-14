(** UTF8 validity of all string-bearing name and declaration object fields.
    It follows from each actual reader and the object loop's state invariant. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import ScanTypes Scan ScanStringValidity ScanObjectInvariant.
Import ListNotations ScanTypes ScanStringValidity.
Unset Implicit Arguments.
Module ScanDisplayStrings.
Definition name(r:NameRec):Prop:=match r with NRStr _ s=>Scan.validUTF8 s=true|_=>True end.
Definition declaration(r:DeclRec):Prop:=match r with
 |DRDef _ _ _ s=>Scan.validUTF8 s=true|DRQuot _ k=>Scan.validUTF8 k=true|_=>True end.
Lemma name_fields:ScanObjectInvariant.fieldsGood(fun st=>Scan.validUTF8(snd st)=true)Scan.strNameFields.
Proof.
 intros key slot E;destruct key;cbn[Scan.strNameFields]in E;try discriminate;inversion E;subst slot;clear E.
 - apply ScanObjectInvariant.slot_preserves;intros;assumption.
 - intros input st V;apply ScanObjectInvariant.slot_establishes with(Q:=fun s=>Scan.validUTF8 s=true).
   + apply ScanStringValidity.string.
   + intros;assumption.
Qed.
Theorem string_name input:good name(Scan.naiveStrName input).
Proof.
 unfold Scan.naiveStrName;apply ScanObjectInvariant.object with(P:=fun st=>Scan.validUTF8(snd st)=true).
 - apply name_fields.
 - reflexivity.
 - intros[p s]H;exact H.
Qed.
Lemma def_fields:ScanObjectInvariant.fieldsGood(fun st=>Scan.validUTF8(Scan.declSafety st)=true)Scan.defFields.
Proof.
 intros key slot E;destruct key;cbn[Scan.defFields Scan.cvSlots]in E;try discriminate;inversion E;subst slot;clear E.
 all:try(apply ScanObjectInvariant.slot_preserves;intros;assumption).
 intros input st V;apply ScanObjectInvariant.slot_establishes with(Q:=fun s=>Scan.validUTF8 s=true).
 - apply ScanStringValidity.string.
 - intros;assumption.
Qed.
Theorem definition input:good declaration(Scan.naiveDefDecl input).
Proof.
 unfold Scan.naiveDefDecl;apply ScanObjectInvariant.object with(P:=fun st=>Scan.validUTF8(Scan.declSafety st)=true).
 - apply def_fields.
 - reflexivity.
 - intros st H;exact H.
Qed.
Lemma quot_fields:ScanObjectInvariant.fieldsGood(fun st=>Scan.validUTF8(Scan.declKind st)=true)Scan.quotFields.
Proof.
 intros key slot E;destruct key;cbn[Scan.quotFields]in E;try discriminate;inversion E;subst slot;clear E.
 all:try(apply ScanObjectInvariant.slot_preserves;intros;assumption).
 intros input st V;apply ScanObjectInvariant.slot_establishes with(Q:=fun s=>Scan.validUTF8 s=true).
 - apply ScanStringValidity.string.
 - intros;assumption.
Qed.
Theorem quotient input:good declaration(Scan.naiveQuotDecl input).
Proof.
 unfold Scan.naiveQuotDecl;apply ScanObjectInvariant.object with(P:=fun st=>Scan.validUTF8(Scan.declKind st)=true).
 - apply quot_fields.
 - reflexivity.
 - intros st H;exact H.
Qed.
End ScanDisplayStrings.
Print Assumptions ScanDisplayStrings.string_name.
Print Assumptions ScanDisplayStrings.definition.
Print Assumptions ScanDisplayStrings.quotient.
