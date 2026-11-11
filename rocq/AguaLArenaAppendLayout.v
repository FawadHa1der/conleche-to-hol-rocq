(** Appending at an actual table slot preserves both tier layouts and metadata. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema
  AguaLArenaSlots AguaLArenaRelation AguaLArenaSchemaArrays AguaLArenaAppend
  AguaLArenaAppendReads AguaLArenaSlotGeometry.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSlots
  AguaLArenaRelation AguaLArenaSchemaArrays AguaLArenaAppend AguaLArenaAppendReads AguaLArenaSlotGeometry.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaAppendLayout.
Local Opaque U W add mul.
Theorem append_header_same s m t vs j c q x : SchemaWF s -> TierLayout s m t ->
  U j<U (slotCount (slotArray s) m t) -> U x<2 ->
  readWord (appendRecord s m t vs j c q) (tierA (slotArray s) t) x=
    readWord m (tierA (slotArray s) t) x.
Proof.
  intros WF Layout Index Meta; destruct (slot_addresses_not_metadata s m t j x Layout Index Meta) as [A B].
  rewrite append_slot_read by exact WF.
  rewrite (proj2 (eqb_false _ _) B),(proj2 (eqb_false _ _) A); reflexivity.
Qed.
Theorem append_header s m t u vs j c q x : SchemaWF s -> U t<2 -> U u<2 ->
  TierLayout s m t -> U j<U (slotCount (slotArray s) m t) -> U x<2 ->
  readWord (appendRecord s m t vs j c q) (tierA (slotArray s) u) x=
    readWord m (tierA (slotArray s) u) x.
Proof.
  intros WF T V Layout Index Meta; destruct (Z.eq_dec (U t) (U u)) as [Same|Different].
  - apply U_injective in Same; subst u; apply append_header_same; assumption.
  - unfold readWord; rewrite append_slot_other; try assumption; [reflexivity|congruence].
Qed.
Theorem append_slot_metadata s m t u vs j c q : SchemaWF s -> U t<2 -> U u<2 ->
  TierLayout s m t -> U j<U (slotCount (slotArray s) m t) ->
  slotCount (slotArray s) (appendRecord s m t vs j c q) u=slotCount (slotArray s) m u /\
  slotOffset (slotArray s) (appendRecord s m t vs j c q) u=slotOffset (slotArray s) m u.
Proof.
  intros WF T V Layout Index; unfold slotCount,slotOffset; split;
    rewrite append_header by (try assumption; rewrite ?zero_unsigned,?one_unsigned; lia);
    reflexivity.
Qed.
Theorem append_slot_start s m t u vs j c q : SchemaWF s -> U t<2 -> U u<2 ->
  TierLayout s m t -> U j<U (slotCount (slotArray s) m t) ->
  slotStart (slotArray s) (appendRecord s m t vs j c q) u=slotStart (slotArray s) m u.
Proof.
  intros WF T V Layout Index; unfold slotStart.
  rewrite (proj2 (append_slot_metadata s m t u vs j c q WF T V Layout Index)); reflexivity.
Qed.
Theorem append_tier_layout s m t u vs j c q : SchemaWF s -> U t<2 -> U u<2 ->
  TierLayout s m t -> U j<U (slotCount (slotArray s) m t) -> TierLayout s m u ->
  TierLayout s (appendRecord s m t vs j c q) u.
Proof.
  intros WF T V Layout Index Other; destruct (append_slot_metadata s m t u vs j c q WF T V Layout Index) as [Count Offset].
  unfold TierLayout in *; rewrite append_size,Count,Offset; exact Other.
Qed.
Theorem append_grow_relation s m t vs j c q : SchemaWF s -> U t<2 ->
  GrowRelation s m -> U j<U (slotCount (slotArray s) m t) ->
  GrowRelation s (appendRecord s m t vs j c q).
Proof.
  intros WF T [Zero One] Index.
  assert (Layout:TierLayout s m t).
  { destruct (tier_small_cases t T) as [-> | ->]; assumption. }
  split; apply append_tier_layout; try assumption;
    rewrite ?zero_unsigned,?one_unsigned; lia.
Qed.
Print Assumptions append_grow_relation.
End AguaLArenaAppendLayout.
