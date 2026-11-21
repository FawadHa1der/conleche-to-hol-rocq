(** Typed core correspondence survives each concrete field update. A list
    field installs its parsed pointer; other fields preserve its seen bit. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL Scan ScanTypes AguaLFrontDeclCorePayload
 AguaLFrontSourceConstantPayload AguaLFrontSourcePayloadNatural.
Import ListNotations X64Words AguaL ScanTypes AguaLFrontDeclCorePayload
 AguaLFrontSourceConstantPayload AguaLFrontSourcePayloadNatural.
Unset Implicit Arguments.
Module AguaLFrontDeclCoreUpdates.
Definition coreName w core:=DeclCore w(declCoreParams core)(declCoreType core)(declCoreValue core).
Definition coreType w core:=DeclCore(declCoreName core)(declCoreParams core)w(declCoreValue core).
Definition coreValue w core:=DeclCore(declCoreName core)(declCoreParams core)(declCoreType core)w.
Definition coreParams w core:=DeclCore(declCoreName core)w(declCoreType core)(declCoreValue core).
Theorem decl_core_name m bit seen mask core source w n:
 Nat.land mask bit=0%nat->DeclCorePayload m bit seen core source->NaturalValue w n->
 DeclCorePayload m bit(Nat.lor seen mask)(coreName w core)
  (Scan.set_declCV(Scan.set_cvName n(Scan.declCV source))source).
Proof.
 intros Separate[Name[TypeValue[Value Params]]]Number.
 unfold DeclCorePayload;cbn[coreName declCoreName declCoreParams declCoreType declCoreValue
  Scan.set_declCV Scan.set_cvName Scan.declCV Scan.declValue cvName cvType cvLevelParams].
 split;[exact Number|split;[exact TypeValue|split;[exact Value|]]].
 intro Present;apply Params;rewrite mask_preserves_parameter in Present by exact Separate;exact Present.
Qed.
Theorem decl_core_type m bit seen mask core source w n:
 Nat.land mask bit=0%nat->DeclCorePayload m bit seen core source->NaturalValue w n->
 DeclCorePayload m bit(Nat.lor seen mask)(coreType w core)
  (Scan.set_declCV(Scan.set_cvType n(Scan.declCV source))source).
Proof.
 intros Separate[Name[TypeValue[Value Params]]]Number.
 unfold DeclCorePayload;cbn[coreType declCoreName declCoreParams declCoreType declCoreValue
  Scan.set_declCV Scan.set_cvType Scan.declCV Scan.declValue cvName cvType cvLevelParams].
 split;[exact Name|split;[exact Number|split;[exact Value|]]].
 intro Present;apply Params;rewrite mask_preserves_parameter in Present by exact Separate;exact Present.
Qed.
Theorem decl_core_value m bit seen mask core source w n:
 Nat.land mask bit=0%nat->DeclCorePayload m bit seen core source->NaturalValue w n->
 DeclCorePayload m bit(Nat.lor seen mask)(coreValue w core)(Scan.set_declValue n source).
Proof.
 intros Separate[Name[TypeValue[Value Params]]]Number.
 unfold DeclCorePayload;cbn[coreValue declCoreName declCoreParams declCoreType declCoreValue
  Scan.set_declValue Scan.declCV Scan.declValue].
 split;[exact Name|split;[exact TypeValue|split;[exact Number|]]].
 intro Present;apply Params;rewrite mask_preserves_parameter in Present by exact Separate;exact Present.
Qed.
Theorem decl_core_params m bit seen core source w ids:
 DeclCorePayload m bit seen core source->ListPointer m w ids->
 DeclCorePayload m bit(Nat.lor seen bit)(coreParams w core)
  (Scan.set_declCV(Scan.set_cvLevelParams ids(Scan.declCV source))source).
Proof.
 intros[Name[TypeValue[Value Params]]]Pointer.
 unfold DeclCorePayload;cbn[coreParams declCoreName declCoreParams declCoreType declCoreValue
  Scan.set_declCV Scan.set_cvLevelParams Scan.declCV Scan.declValue cvName cvType cvLevelParams].
 split;[exact Name|split;[exact TypeValue|split;[exact Value|intro;exact Pointer]]].
Qed.
Theorem decl_core_other m bit seen mask core source next:
 Nat.land mask bit=0%nat->Scan.declCV next=Scan.declCV source->Scan.declValue next=Scan.declValue source->
 DeclCorePayload m bit seen core source->DeclCorePayload m bit(Nat.lor seen mask)core next.
Proof.
 intros Separate CV Value[Name[TypeValue[Number Params]]];unfold DeclCorePayload;rewrite CV,Value.
 split;[exact Name|split;[exact TypeValue|split;[exact Number|]]].
 intro Present;apply Params;rewrite mask_preserves_parameter in Present by exact Separate;exact Present.
Qed.
End AguaLFrontDeclCoreUpdates.
Print Assumptions AguaLFrontDeclCoreUpdates.decl_core_params.
