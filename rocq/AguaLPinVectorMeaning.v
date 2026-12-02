(** Transport ordered incoming pin meanings through the checked allocation
    and readback of the actual workspace vector. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaMemory AguaLArenaNameStores
 AguaLFrontNameMeaning AguaLHoistFrame AguaLHoistNamesFrame AguaLArenaNameGraph AguaLFrontPersistentNameEquality.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaNameStores
 AguaLFrontNameMeaning AguaLHoistFrame.
Unset Implicit Arguments.
Module AguaLPinVectorMeaning.
Definition NamedVector m base names:=forall position name,nth_error names position=Some name->
 FrontNameMeaning m(readWord m(tier0 200)(add base(W(Z.of_nat position))))name.
Theorem corresponding m values names:
 Forall2(FrontNameMeaning m)values names->forall position name,nth_error names position=Some name->
 exists value,nth_error values position=Some value/\FrontNameMeaning m value name.
Proof.
 intro Related;induction Related as[|value name values names Head Tail IH];intros position selected Found;destruct position as[|position];try discriminate.
 - injection Found as Same;subst selected;exists value;split;[reflexivity|exact Head].
 - exact(IH position selected Found).
Qed.
Theorem observed graph before after base values names:
 NameStores graph before->HoistFrame before after->Forall2(FrontNameMeaning before)values names->
 (forall position value,nth_error values position=Some value->readWord after(tier0 200)(add base(W(Z.of_nat position)))=value)->
 NamedVector after base names.
Proof.
 intros Stores Frame Related Reads position name Found.
 destruct(corresponding before values names Related position name Found)as[value[At Meaning]].
 rewrite(Reads position value At).
 exact(AguaLHoistNamesFrame.name graph before after value name Frame Stores Meaning).
Qed.
Theorem comparison graph m base names key name:
 NameStores graph m->AguaLArenaNameGraph.nameScratchOpen graph=false->
 NamedVector m base names->FrontNameMeaning m key name->
 forall position selected,nth_error names position=Some selected->
 eqb key(readWord m(tier0 200)(add base(W(Z.of_nat position))))=Syntax.Name_eqb name selected.
Proof.
 intros Stores Closed Vector Key position selected Found.
 exact(AguaLFrontPersistentNameEquality.comparison graph m key _ name selected
  Stores Closed Key(Vector position selected Found)).
Qed.
End AguaLPinVectorMeaning.
Print Assumptions AguaLPinVectorMeaning.observed.
