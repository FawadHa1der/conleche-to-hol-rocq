(** Classification of every strict ordinary declaration field. The
    parameter bit and required masks come from the actual five source
    declaration parsers, including optional fields and dropped all lists. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Scan ScanTypes ScanCursorObject ScanCursorObjectReaders
 ScanCursorResult ScanCursorNatList ScanCursorHints ScanFastString
 ScanCursorAxiomDecl ScanCursorDefDecl ScanCursorThmDecl ScanCursorOpaqueDecl ScanCursorQuotDecl.
Import ListNotations ScanTypes ScanCursorObject.
Unset Implicit Arguments.
Module AguaLFrontDeclCoreFields.
Inductive DeclCoreField:=CoreName|CoreType|CoreValue|CoreParams|CoreDrop|CoreUnsafe|CoreHints|CoreSafety|CoreQuotient.
Definition coreFieldKey field:=match field with
 |CoreName=>kName|CoreType=>kType|CoreValue=>kValue|CoreParams=>kLevelParams|CoreDrop=>kAll
 |CoreUnsafe=>kIsUnsafe|CoreHints=>kHints|CoreSafety=>kSafety|CoreQuotient=>kKind end.
Definition coreFieldSlot bit field:Slot Scan.DeclFields:=match field with
 |CoreName=>slotOf bit ScanCursorObjectReaders.natural(fun x r=>Scan.set_declCV(Scan.set_cvName x(Scan.declCV r))r)
 |CoreType=>slotOf bit ScanCursorObjectReaders.natural(fun x r=>Scan.set_declCV(Scan.set_cvType x(Scan.declCV r))r)
 |CoreValue=>slotOf bit ScanCursorObjectReaders.natural Scan.set_declValue
 |CoreParams=>slotOf bit ScanCursorNatList.scanNatList(fun x r=>Scan.set_declCV(Scan.set_cvLevelParams x(Scan.declCV r))r)
 |CoreDrop=>ScanCursorObjectReaders.slotDrop bit ScanCursorNatList.scanNatList
 |CoreUnsafe=>slotOf bit ScanCursorResult.scanBool Scan.set_declUnsafe
 |CoreHints=>slotOf bit ScanCursorHints.scanHints Scan.set_declHints
 |CoreSafety=>slotOf bit ScanFastString.scanString Scan.set_declSafety
 |CoreQuotient=>slotOf bit ScanFastString.scanString Scan.set_declKind end.
Inductive OrdinaryDeclKind:=OrdinaryAxiom|OrdinaryDefinition|OrdinaryTheorem|OrdinaryOpaque|OrdinaryQuotient.
Definition ordinaryFields kind:=match kind with
 |OrdinaryAxiom=>ScanCursorAxiomDecl.fields|OrdinaryDefinition=>ScanCursorDefDecl.fields
 |OrdinaryTheorem=>ScanCursorThmDecl.fields|OrdinaryOpaque=>ScanCursorOpaqueDecl.fields
 |OrdinaryQuotient=>ScanCursorQuotDecl.fields end.
Definition ordinaryParamBit kind:=match kind with OrdinaryDefinition|OrdinaryOpaque=>4|_=>2 end.
Definition ordinaryRequired kind:=match kind with
 |OrdinaryAxiom|OrdinaryQuotient=>15|OrdinaryDefinition=>124|OrdinaryTheorem=>30|OrdinaryOpaque=>62 end.
Theorem ordinary_parameter_required kind:
 ordinaryParamBit kind<>0 /\Nat.land(ordinaryRequired kind)(ordinaryParamBit kind)=ordinaryParamBit kind.
Proof. destruct kind;vm_compute;split;congruence. Qed.
Theorem ordinary_field_classification kind key slot:
 ordinaryFields kind key=Some slot->exists field,
 key=coreFieldKey field /\slot=coreFieldSlot(mask slot)field /\
 match field with CoreParams=>mask slot=ordinaryParamBit kind
 |_=>Nat.land(mask slot)(ordinaryParamBit kind)=0 end.
Proof.
 destruct kind,key;cbn[ordinaryFields ScanCursorAxiomDecl.fields ScanCursorDefDecl.fields
  ScanCursorThmDecl.fields ScanCursorOpaqueDecl.fields ScanCursorQuotDecl.fields];
 intro Selected;try discriminate;injection Selected as Selected;subst slot.
 all:first[exists CoreName;repeat split;reflexivity|exists CoreType;repeat split;reflexivity
  |exists CoreValue;repeat split;reflexivity|exists CoreParams;repeat split;reflexivity
  |exists CoreDrop;repeat split;reflexivity|exists CoreUnsafe;repeat split;reflexivity
  |exists CoreHints;repeat split;reflexivity|exists CoreSafety;repeat split;reflexivity
  |exists CoreQuotient;repeat split;reflexivity].
Qed.
End AguaLFrontDeclCoreFields.
Print Assumptions AguaLFrontDeclCoreFields.ordinary_field_classification.
