(** The numeric push's real capacity and shifted-length guards imply the
    mathematical two-word append room, including possibly wrapped len64. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLCapacityWords AguaLBceArithmetic
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaAppendContracts.
Import X64Words X64CompilerBin AguaL AguaLCapacityWords AguaLBceArithmetic
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaAppendContracts.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNumberPushRoom.
Local Opaque U W evalBin.
Theorem number_push_room m t :
  U (count (constructorSchema CNum) m t)<67108864 ->
  U (count (constructorSchema CNum) m t)<U (evalBin BShr (len64 m (tierA 37 t)) (W 1)) ->
  PushRoom (constructorSchema CNum) m t.
Proof.
  intros Cap Room; unfold PushRoom; split; [exact Cap|].
  assert (One:U (W 1)=1) by reflexivity.
  rewrite shr_unsigned,One in Room.
  change (U (count (constructorSchema CNum) m t)<Z.shiftr (U (len64 m (tierA 37 t))) 1) in Room.
  rewrite Z.shiftr_div_pow2 in Room by lia; change (U (count (constructorSchema CNum) m t)<U (len64 m (tierA 37 t))/2) in Room.
  pose proof (observed_length_le (tierA 37 t) m) as Length.
  pose proof (Z.div_mod (U (len64 m (tierA 37 t))) 2 ltac:(lia)) as Div.
  pose proof (Z.mod_pos_bound (U (len64 m (tierA 37 t))) 2 ltac:(lia)) as Mod.
  change (2*(U (count (constructorSchema CNum) m t)+1)<=Z.of_nat (List.length (words m (tierA 37 t)))); lia.
Qed.
Print Assumptions number_push_room.
End AguaLArenaNumberPushRoom.
