(** The original count and multiplicative capacity guards imply mathematical
    four-word append room. The count guard proves both arithmetic operations do not wrap. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLCapacityWords AguaLArenaSchema AguaLArenaSchemas AguaLArenaAppendContracts.
Import X64Words AguaL AguaLCapacityWords AguaLArenaSchema AguaLArenaSchemas AguaLArenaAppendContracts.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaStringPushRoom.
Local Opaque U W.
Theorem string_push_room m t :
  U (count (constructorSchema CStr) m t)<67108864 ->
  U (mul (add (count (constructorSchema CStr) m t) (W 1)) (W 4))<=U (len64 m (tierA 35 t)) ->
  PushRoom (constructorSchema CStr) m t.
Proof.
  intros Cap Room; unfold PushRoom; split; [exact Cap|].
  pose proof (U_range (count (constructorSchema CStr) m t)) as Range.
  assert (One:U (W 1)=1) by reflexivity; assert (Four:U (W 4)=4) by reflexivity.
  rewrite mul_unsigned,add_unsigned,One,Four in Room.
  rewrite (Z.mod_small (U (count (constructorSchema CStr) m t)+1)) in Room by (unfold wordModulus in *;lia).
  rewrite Z.mod_small in Room by (unfold wordModulus in *;lia).
  pose proof (observed_length_le (tierA 35 t) m) as Length.
  change (4*(U (count (constructorSchema CStr) m t)+1)<=Z.of_nat (List.length (words m (tierA 35 t))));lia.
Qed.
Print Assumptions string_push_room.
End AguaLArenaStringPushRoom.
