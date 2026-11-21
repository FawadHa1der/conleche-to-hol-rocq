(** The actual shifted-capacity guard implies mathematical four-word append
    room; all divisions and lengths are interpreted without modular loss. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLCapacityWords AguaLArenaHandleBitOps AguaLArenaSchema AguaLArenaSchemas AguaLArenaAppendContracts.
Import X64Words X64CompilerBin AguaL AguaLCapacityWords AguaLArenaHandleBitOps AguaLArenaSchema AguaLArenaSchemas AguaLArenaAppendContracts.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaLiteralPushRoom.
Local Opaque U W.
Theorem literal_push_room m t:
 U(count(constructorSchema CLit)m t)<67108864->
 U(count(constructorSchema CLit)m t)<U(evalBin BShr(len64 m(tierA 2 t))(W 2))->PushRoom(constructorSchema CLit)m t.
Proof.
 intros Cap Room;unfold PushRoom;split;[exact Cap|].
 rewrite word_shift_value in Room by lia;change(2^2)with 4 in Room.
 pose proof(U_range(len64 m(tierA 2 t)))as Range.
 pose proof(Z.div_mod(U(len64 m(tierA 2 t)))4 ltac:(lia))as Division.
 pose proof(Z.mod_pos_bound(U(len64 m(tierA 2 t)))4 ltac:(lia))as Remainder.
 pose proof(observed_length_le(tierA 2 t)m)as Length.
 change(4*(U(count(constructorSchema CLit)m t)+1)<=Z.of_nat(List.length(words m(tierA 2 t))));lia.
Qed.
End AguaLArenaLiteralPushRoom.
Print Assumptions AguaLArenaLiteralPushRoom.literal_push_room.
