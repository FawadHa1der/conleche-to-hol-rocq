(** Distinct record, slot and control arrays, including actual tier masking. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSlots.
Import X64Words AguaL AguaLArenaSchema AguaLArenaSlots.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaSchemaArrays.
Definition tierBit t := W (Z.land (U t) 1).
Lemma tier_eq_refl a : tierEq a a=true.
Proof. unfold tierEq; rewrite Nat.eqb_refl,Bool.eqb_reflx; reflexivity. Qed.
Lemma tier_array_distinct a b t u : a<>b -> tierA a t<>tierA b u.
Proof. intros Different Same; apply (f_equal arr) in Same; exact (Different Same). Qed.
Lemma tier_control_distinct a t : a<>1%nat -> tierA a t<>tier0 1.
Proof. intros Different Same; apply (f_equal arr) in Same; exact (Different Same). Qed.
Lemma tier_small_cases t : U t<2 -> t=W 0 \/ t=W 1.
Proof.
  intro Small; pose proof (U_range t); assert (Cases:U t=0 \/ U t=1) by lia.
  destruct Cases as [Zero|One]; [left|right]; apply U_injective;
    [rewrite zero_unsigned|rewrite one_unsigned]; assumption.
Qed.
Lemma tier_bit_small t : U t<2 -> tierBit t=t.
Proof. intro Small; destruct (tier_small_cases t Small) as [-> | ->]; reflexivity. Qed.
Lemma tier_array_injective a t u : U t<2 -> U u<2 -> tierA a t=tierA a u -> t=u.
Proof.
  intros T V; destruct (tier_small_cases t T) as [-> | ->];
    destruct (tier_small_cases u V) as [-> | ->]; intro Eq; try reflexivity; discriminate.
Qed.
Lemma schema_records_slots s t u : SchemaWF s -> tierA (recordArray s) t<>tierA (slotArray s) u.
Proof. intro WF; apply tier_array_distinct,records_slots_distinct; exact WF. Qed.
Lemma schema_records_control s t : SchemaWF s -> tierA (recordArray s) t<>tier0 1.
Proof. intro WF; apply tier_control_distinct,records_ctl_distinct; exact WF. Qed.
Lemma schema_slots_control s t : SchemaWF s -> tierA (slotArray s) t<>tier0 1.
Proof. intro WF; apply tier_control_distinct,slots_ctl_distinct; exact WF. Qed.
Print Assumptions tier_array_injective.
End AguaLArenaSchemaArrays.
