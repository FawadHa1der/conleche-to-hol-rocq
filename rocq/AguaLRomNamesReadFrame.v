(** Ordered reserved-pin meanings survive actual name-graph extension when
    the corresponding physical pin array is retained. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import X64Words AguaL AguaLArenaNameLevelState
 AguaLArenaNameGraphExtension AguaLRomNamesPins.
Import ListNotations X64Words AguaL AguaLArenaNameLevelState
 AguaLArenaNameGraphExtension AguaLRomNamesPins.
Unset Implicit Arguments.
Module AguaLRomNamesReadFrame.
Theorem ordered names names' levels levels' before after base values:
 NameLevelState names levels before->NameLevelState names' levels' after->NameViewsExtend names names'->
 words after(tier0 128)=words before(tier0 128)->
 NamesPinned before base values->NamesPinned after base values.
Proof.
 intros Before After Views Words;revert base;induction values as[|name rest IH];intros base Pinned;[exact I|].
 destruct Pinned as[Head Tail];split.
 - exact(name_pins_read_frame names names' levels levels' before after Before After Views Words base name Head).
 - exact(IH _ Tail).
Qed.
End AguaLRomNamesReadFrame.
Print Assumptions AguaLRomNamesReadFrame.ordered.
