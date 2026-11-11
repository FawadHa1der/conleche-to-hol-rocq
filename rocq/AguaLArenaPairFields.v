(** Concrete record accessors for all two-field exact tables: six packed
    schemas and the separate two-word free-variable schema. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaPackKey.
Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaPackKey.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPairFields.
Local Opaque U W.
Theorem key_low_unsigned w : U (keyLow w)=U w mod 4294967296.
Proof. unfold keyLow; rewrite U_W,Z.mod_small; [reflexivity|pose proof (Z.mod_pos_bound (U w) 4294967296 ltac:(lia)); unfold wordModulus; lia]. Qed.
Theorem key_high_unsigned w : U (keyHigh w)=U w/4294967296.
Proof.
  pose proof (U_range w); assert (Q:0<=U w/4294967296<4294967296).
  { split; [apply Z.div_pos; lia|apply Z.div_lt_upper_bound; [lia|unfold wordModulus in *; lia]]. }
  unfold keyHigh; rewrite U_W,Z.mod_small; [reflexivity|unfold wordModulus; lia].
Qed.
Theorem key_low_bound w : U (keyLow w)<4294967296.
Proof. rewrite key_low_unsigned; pose proof (Z.mod_pos_bound (U w) 4294967296 ltac:(lia)); lia. Qed.
Theorem key_high_bound w : U (keyHigh w)<4294967296.
Proof. rewrite key_high_unsigned; apply Z.div_lt_upper_bound; [lia|pose proof (U_range w); unfold wordModulus in *; lia]. Qed.
Theorem pack_key_roundtrip w : packKey (keyLow w) (keyHigh w)=w.
Proof.
  apply U_injective; rewrite pack_key_value by (apply key_low_bound || apply key_high_bound).
  rewrite key_low_unsigned,key_high_unsigned; pose proof (Z.div_mod (U w) 4294967296 ltac:(lia)); lia.
Qed.
Theorem key_low_instruction w : evalBin BAnd w (W 4294967295)=keyLow w.
Proof.
  unfold evalBin,keyLow; change (W (Z.land (U w) (Z.ones 32))=W (U w mod 4294967296)).
  rewrite Z.land_ones by lia; reflexivity.
Qed.
Theorem key_high_instruction w : evalBin BShr w (W 32)=keyHigh w.
Proof.
  unfold evalBin,keyHigh; change (W (Z.shiftr (U w) 32)=W (U w/4294967296)).
  rewrite Z.shiftr_div_pow2 by lia; reflexivity.
Qed.
Definition packedFieldLow schema m t i := keyLow (field schema m t i (W 0)).
Definition packedFieldHigh schema m t i := keyHigh (field schema m t i (W 0)).
Definition separateFieldLow schema m t i := field schema m t i (W 0).
Definition separateFieldHigh schema m t i := field schema m t i (W 1).
Theorem packed_field_key schema m t i key :
  (U (packedFieldLow schema m t i)<4294967296 /\ U (packedFieldHigh schema m t i)<4294967296 /\
    key=packKey (packedFieldLow schema m t i) (packedFieldHigh schema m t i)) <->
  key=field schema m t i (W 0).
Proof.
  unfold packedFieldLow,packedFieldHigh; rewrite pack_key_roundtrip; split; [tauto|].
  intro Key; split; [apply key_low_bound|split; [apply key_high_bound|exact Key]].
Qed.
Print Assumptions packed_field_key.
End AguaLArenaPairFields.
