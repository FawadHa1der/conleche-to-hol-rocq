(** Hoisting retains the ordered semantic reserved pins when its exact
    source footprint excludes the pin array. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaMemory AguaLArenaNameStores
 AguaLRomNamePins AguaLRomNamesPins AguaLHoistFrame AguaLHoistNamesFrame.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaNameStores
 AguaLRomNamePins AguaLRomNamesPins AguaLHoistFrame.
Unset Implicit Arguments.
Module AguaLHoistPinNamesFrame.
Theorem pin names before after index name:
 NameStores names before->HoistFrame before after->
 words after(tier0 128)=words before(tier0 128)->
 NamePinAt before index name->NamePinAt after index name.
Proof.
 intros Names Frame Pins Meaning;unfold NamePinAt in *.
 assert(Read:readWord after(tier0 128)index=readWord before(tier0 128)index).
 { unfold readWord;rewrite Pins;reflexivity. }
 rewrite Read;exact(AguaLHoistNamesFrame.name names before after _ name Frame Names Meaning).
Qed.
Theorem ordered names before after base values:
 NameStores names before->HoistFrame before after->
 words after(tier0 128)=words before(tier0 128)->
 NamesPinned before base values->NamesPinned after base values.
Proof.
 intros Names Frame Pins;revert base;induction values as[|name rest IH];intros base Pinned;[exact I|].
 destruct Pinned as[Head Tail];split.
 - exact(pin names before after base name Names Frame Pins Head).
 - exact(IH _ Tail).
Qed.
End AguaLHoistPinNamesFrame.
Print Assumptions AguaLHoistPinNamesFrame.ordered.
