(** The original count and multiplicative capacity guards imply mathematical
    three-word append room. The count guard proves both arithmetic operations do not wrap. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLCapacityWords AguaLArenaSchema AguaLArenaSchemas AguaLArenaAppendContracts.
Import X64Words AguaL AguaLCapacityWords AguaLArenaSchema AguaLArenaSchemas AguaLArenaAppendContracts.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaUniverseListPushRoom.
Local Opaque U W.
Theorem universe_list_push_room m t :
  U (count (constructorSchema CLevels) m t)<67108864 ->
  U (mul (add (count (constructorSchema CLevels) m t) (W 1)) (W 3))<=U (len64 m (tierA 39 t)) ->
  PushRoom (constructorSchema CLevels) m t.
Proof.
  intros Cap Room; unfold PushRoom; split; [exact Cap|].
  pose proof (U_range (count (constructorSchema CLevels) m t)) as Range.
  assert (One:U (W 1)=1) by reflexivity; assert (Three:U (W 3)=3) by reflexivity.
  rewrite mul_unsigned,add_unsigned,One,Three in Room.
  rewrite (Z.mod_small (U (count (constructorSchema CLevels) m t)+1)) in Room by (unfold wordModulus in *;lia).
  rewrite Z.mod_small in Room by (unfold wordModulus in *;lia).
  pose proof (observed_length_le (tierA 39 t) m) as Length.
  change (3*(U (count (constructorSchema CLevels) m t)+1)<=Z.of_nat (List.length (words m (tierA 39 t))));lia.
Qed.
Print Assumptions universe_list_push_room.
End AguaLArenaUniverseListPushRoom.
