(** Reserved vector cells retain source name meanings through arena extension
    and checked writes. Distinct cells keep their prior concrete handles. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaMemory AguaLBceFacts AguaLArenaSchemaArrays
 AguaLArenaNameLevelState AguaLArenaNameGraphExtension AguaLFrontNameMeaning AguaLFrontLowArrayFrame.
Import X64Words AguaL AguaLArenaMemory AguaLBceFacts AguaLArenaSchemaArrays AguaLArenaNameLevelState
 AguaLArenaNameGraphExtension AguaLFrontNameMeaning AguaLFrontLowArrayFrame.
Unset Implicit Arguments.
Module AguaLRomNamePins.
Definition NamePinAt m index name:=FrontNameMeaning m(readWord m(tier0 128)index)name.
Theorem name_pin_extend names names' levels levels' before after index name:
 NameLevelState names levels before->NameLevelState names' levels' after->NameViewsExtend names names'->
 readWord after(tier0 128)index=readWord before(tier0 128)index->
 NamePinAt before index name->NamePinAt after index name.
Proof.
 intros Before After Views Read Meaning;unfold NamePinAt in *;rewrite Read.
 exact(front_name_meaning_extend names names' before after _ name
 (state_names _ _ _ Before)(state_names _ _ _ After)Views Meaning).
Qed.
Theorem name_meaning_pin_store names levels m index value name:
 NameLevelState names levels m->FrontNameMeaning m value name->
 FrontNameMeaning(set64 m(tier0 128)index value)value name.
Proof.
 intros Shared Meaning.
 exact(front_name_meaning_extend names names m(set64 m(tier0 128)index value)value name
 (state_names _ _ _ Shared)
 (state_names _ _ _(low_array_shared names levels m(set64 m(tier0 128)index value)(pin_store_low_arrays m index value)Shared))
 (fun _ _ H=>H)Meaning).
Qed.
Theorem name_pin_store names levels m index value name:
 NameLevelState names levels m->FrontNameMeaning m value name->bound index(words m(tier0 128))=true->
 NamePinAt(set64 m(tier0 128)index value)index name.
Proof.
 intros Shared Meaning Room;unfold NamePinAt;rewrite read_word_set64,tier_eq_refl,eqb_refl,Room;cbn[andb].
 exact(name_meaning_pin_store names levels m index value name Shared Meaning).
Qed.
Theorem name_pin_store_other names levels m index value previous name:
 NameLevelState names levels m->index<>previous->NamePinAt m previous name->
 NamePinAt(set64 m(tier0 128)index value)previous name.
Proof.
 intros Shared Different Meaning;unfold NamePinAt in *;rewrite read_word_set64_index by exact Different.
 exact(front_name_meaning_extend names names m(set64 m(tier0 128)index value)_ name
 (state_names _ _ _ Shared)
 (state_names _ _ _(low_array_shared names levels m(set64 m(tier0 128)index value)(pin_store_low_arrays m index value)Shared))
 (fun _ _ H=>H)Meaning).
Qed.
End AguaLRomNamePins.
Print Assumptions AguaLRomNamePins.name_pin_store.
Print Assumptions AguaLRomNamePins.name_pin_store_other.
