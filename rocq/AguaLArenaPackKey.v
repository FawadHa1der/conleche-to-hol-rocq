(** Actual packed two-word keys: the source or/shift expression is injective
    on two 32-bit fields and its halves decode exactly. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin.
Import X64Words X64CompilerBin.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPackKey.
Definition packKey a b := evalBin BOr a (evalBin BShl b (W 32)).
Definition keyLow w := W (U w mod 4294967296).
Definition keyHigh w := W (U w / 4294967296).
Lemma disjoint_halves a b : 0<=a<4294967296 -> Z.land a (Z.shiftl b 32)=0.
Proof.
  intro A; apply Z.bits_inj'; intros n N; rewrite Z.land_spec,Z.bits_0.
  destruct (Z_lt_ge_dec n 32) as [Low|High].
  - rewrite Z.shiftl_spec_low by lia; apply andb_false_r.
  - assert (Mod:a mod 2^32=a) by (apply Z.mod_small; exact A).
    rewrite <-Mod; rewrite Z.mod_pow2_bits_high by lia; reflexivity.
Qed.
Lemma or_shift_value a b : 0<=a<4294967296 -> Z.lor a (Z.shiftl b 32)=a+b*4294967296.
Proof.
  intro A; rewrite <-Z.lxor_lor,<-Z.add_nocarry_lxor by (apply disjoint_halves; exact A).
  rewrite Z.shiftl_mul_pow2 by lia; reflexivity.
Qed.
Local Opaque U W.
Theorem pack_key_value a b : U a<4294967296 -> U b<4294967296 -> U (packKey a b)=U a+U b*4294967296.
Proof.
  intros A B; pose proof (U_range a) as AR; pose proof (U_range b) as BR.
  assert (Shift:U (W (Z.shiftl (U b) 32))=Z.shiftl (U b) 32).
  { rewrite U_W,Z.mod_small; [reflexivity|rewrite Z.shiftl_mul_pow2 by lia; unfold wordModulus; cbn; lia]. }
  unfold packKey; cbn [evalBin].
  change (U (W (Z.lor (U a) (U (W (Z.shiftl (U b) 32)))))=U a+U b*4294967296).
  rewrite Shift,U_W,or_shift_value by lia; apply Z.mod_small; unfold wordModulus; lia.
Qed.
Theorem pack_key_low a b : U a<4294967296 -> U b<4294967296 -> keyLow (packKey a b)=a.
Proof.
  intros A B; unfold keyLow; rewrite pack_key_value by assumption.
  rewrite Z.add_mod,Z.mod_mul,Z.add_0_r,Z.mod_mod by lia.
  rewrite Z.mod_small by (pose proof (U_range a); lia); apply W_U.
Qed.
Theorem pack_key_high a b : U a<4294967296 -> U b<4294967296 -> keyHigh (packKey a b)=b.
Proof.
  intros A B; unfold keyHigh; rewrite pack_key_value by assumption.
  replace ((U a+U b*4294967296)/4294967296) with (U b).
  - apply W_U.
  - apply Z.div_unique with (r:=U a); [left; pose proof (U_range a); lia|ring].
Qed.
Theorem pack_key_injective a b c d : U a<4294967296 -> U b<4294967296 -> U c<4294967296 -> U d<4294967296 ->
  packKey a b=packKey c d -> a=c /\ b=d.
Proof.
  intros A B C D Same; split.
  - rewrite <-(pack_key_low a b A B),Same; apply pack_key_low; assumption.
  - rewrite <-(pack_key_high a b A B),Same; apply pack_key_high; assumption.
Qed.
Print Assumptions pack_key_injective.
End AguaLArenaPackKey.
