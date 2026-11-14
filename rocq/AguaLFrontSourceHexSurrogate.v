(** The source decoder's d/D low-surrogate head is exactly the physical
    three-digit decoder plus the fixed high nibble. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import AguaLFrontHexScalar AguaLFrontSourceHex Scan.
Import AguaLFrontHexScalar AguaLFrontSourceHex.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceHexSurrogate.
Lemma source_hex_three a b c : option_map Z.of_nat(Scan.hex4 48 a b c)=
 hexScalar3 (Z.of_nat a)(Z.of_nat b)(Z.of_nat c).
Proof.
 unfold Scan.hex4,hexScalar3;change(Scan.hexVal 48)with(Some 0%nat).
 rewrite <-!source_hex_digit;destruct(Scan.hexVal a),(Scan.hexVal b),(Scan.hexVal c);
 cbn[option_map];try reflexivity;rewrite !Nat2Z.inj_add,!Nat2Z.inj_mul;reflexivity.
Qed.
Lemma source_surrogate_hex prefix a b c : prefix=100%nat \/ prefix=68%nat ->
 option_map Z.of_nat(Scan.hex4 prefix a b c)=
 option_map(fun low=>53248+low)(hexScalar3(Z.of_nat a)(Z.of_nat b)(Z.of_nat c)).
Proof.
 intro Head;destruct Head as [Head|Head];subst prefix;
 unfold Scan.hex4,hexScalar3;
 [change(Scan.hexVal 100)with(Some 13%nat)|change(Scan.hexVal 68)with(Some 13%nat)];
 rewrite <-!source_hex_digit;destruct(Scan.hexVal a),(Scan.hexVal b),(Scan.hexVal c);
 cbv beta iota zeta delta [option_map];try reflexivity;f_equal;rewrite !Nat2Z.inj_add,!Nat2Z.inj_mul;change(Z.of_nat 13)with 13;change(Z.of_nat 4096)with 4096;change(Z.of_nat 256)with 256;change(Z.of_nat 16)with 16;ring.
Qed.
Lemma source_surrogate_threshold low : (56320<=?53248+low)=(3072<=?low).
Proof. apply Bool.eq_true_iff_eq;rewrite !Z.leb_le;lia. Qed.
Lemma source_surrogate_remainder low : (53248+low) mod 1024=low mod 1024.
Proof. rewrite Z.add_mod by lia;change(53248 mod 1024)with 0;rewrite Z.add_0_l,Z.mod_mod by lia;reflexivity. Qed.
Print Assumptions source_surrogate_hex.
End AguaLFrontSourceHexSurrogate.
