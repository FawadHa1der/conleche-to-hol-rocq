(** The opposite tier's node count survives an append. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema
  AguaLArenaAppend AguaLArenaAppendReads AguaLArenaAppendFrames.
Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaAppend
  AguaLArenaAppendReads AguaLArenaAppendFrames.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaAppendOtherCount.
Local Opaque U W add mul eqb.
Theorem append_count_other s m t u vs j c q : SchemaWF s -> U t<2 -> U u<2 -> t<>u ->
  count s (appendRecord s m t vs j c q) u=count s m u.
Proof.
  intros WF T V Different; unfold count; rewrite append_control by assumption.
  assert (Separate:add (countAddress s) t<>add (countAddress s) u).
  { intro Same; apply (f_equal U) in Same; rewrite !count_address_value in Same by assumption.
    apply Different,U_injective; lia. }
  rewrite (proj2 (eqb_false _ _) Separate); reflexivity.
Qed.
End AguaLArenaAppendOtherCount.
