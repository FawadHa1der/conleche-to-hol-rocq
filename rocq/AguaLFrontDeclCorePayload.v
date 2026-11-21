(** Typed declaration core correspondence, with parameter provenance tied
    to the strict source parser's required-field mask. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL Scan ScanTypes AguaLFrontSourceConstantPayload AguaLFrontSourcePayloadNatural.
Import ListNotations X64Words AguaL ScanTypes AguaLFrontSourceConstantPayload AguaLFrontSourcePayloadNatural.
Unset Implicit Arguments.
Module AguaLFrontDeclCorePayload.
Record DeclCoreWords:=DeclCore{
 declCoreName:word;declCoreParams:word;declCoreType:word;declCoreValue:word}.
Definition declCoreInitial:=DeclCore(W 0)(W 0)(W 0)(W 0).
Definition declCoreSlots(values:list word):=DeclCore(nth 1 values(W 0))(nth 2 values(W 0))(nth 3 values(W 0))(nth 4 values(W 0)).
Lemma core_slots_equal values core:
 nth 1 values(W 0)=declCoreName core->nth 2 values(W 0)=declCoreParams core->
 nth 3 values(W 0)=declCoreType core->nth 4 values(W 0)=declCoreValue core->declCoreSlots values=core.
Proof. destruct core;unfold declCoreSlots;cbn;intros;congruence. Qed.
Definition DeclCorePayload m paramBit seen core(source:Scan.DeclFields):Prop:=
 NaturalValue(declCoreName core)(cvName(Scan.declCV source))/\
 NaturalValue(declCoreType core)(cvType(Scan.declCV source))/\
 NaturalValue(declCoreValue core)(Scan.declValue source)/\
 (Nat.land seen paramBit=paramBit->ListPointer m(declCoreParams core)(cvLevelParams(Scan.declCV source))).
Lemma mask_preserves_parameter seen bit mask:Nat.land mask bit=0%nat->
 Nat.land(Nat.lor seen mask)bit=Nat.land seen bit.
Proof. intro Separate;rewrite Nat.land_lor_distr_l,Separate,Nat.lor_0_r;reflexivity. Qed.
Lemma parameter_mask_present seen bit:Nat.land(Nat.lor seen bit)bit=bit.
Proof. apply Nat.bits_inj;intro n;rewrite Nat.land_spec,Nat.lor_spec;destruct(Nat.testbit seen n),(Nat.testbit bit n);reflexivity. Qed.
Lemma required_parameter_present seen required bit:Nat.land required bit=bit->Nat.land seen required=required->Nat.land seen bit=bit.
Proof. intros Contains Required;rewrite <-Contains at 1;rewrite Nat.land_assoc,Required;exact Contains. Qed.
Lemma decl_core_initial m paramBit:paramBit<>0%nat->DeclCorePayload m paramBit 0 declCoreInitial Scan.initialDecl.
Proof.
 intro Nonzero;repeat split;try apply zero_value.
 intro Present;rewrite Nat.land_0_l in Present;congruence.
Qed.
Theorem decl_core_required m paramBit seen required core source:
 Nat.land required paramBit=paramBit->Nat.land seen required=required->DeclCorePayload m paramBit seen core source->
 NaturalValue(declCoreName core)(cvName(Scan.declCV source))/\NaturalValue(declCoreType core)(cvType(Scan.declCV source))/\
 NaturalValue(declCoreValue core)(Scan.declValue source)/\ListPointer m(declCoreParams core)(cvLevelParams(Scan.declCV source)).
Proof.
 intros Contains Required[Name[TypeValue[Value Params]]];repeat split;try assumption.
 apply Params;eapply required_parameter_present;[exact Contains|exact Required].
Qed.
End AguaLFrontDeclCorePayload.
Print Assumptions AguaLFrontDeclCorePayload.decl_core_required.
