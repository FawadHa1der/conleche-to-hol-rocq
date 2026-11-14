(** Exact source hexadecimal decoding from the scalarized physical reader. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaLFrontHexArithmetic AguaLFrontHexScalar
 AguaLFrontSourceUtf8 ScanTypes Scan.
Import X64Words AguaLFrontHexArithmetic AguaLFrontHexScalar AguaLFrontSourceUtf8.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceHex.
Lemma source_hex_digit n : option_map Z.of_nat(Scan.hexVal n)=hexDigitZ(Z.of_nat n).
Proof.
 unfold Scan.hexVal,Scan.inRange,hexDigitZ;rewrite !nat_le_z.
 change(Z.of_nat 48)with 48;change(Z.of_nat 57)with 57;
 change(Z.of_nat 65)with 65;change(Z.of_nat 70)with 70;
 change(Z.of_nat 97)with 97;change(Z.of_nat 102)with 102.
 destruct((48<=?Z.of_nat n)&&(Z.of_nat n<=?57)) eqn:D;
 destruct((65<=?Z.of_nat n)&&(Z.of_nat n<=?70)) eqn:U;
 destruct((97<=?Z.of_nat n)&&(Z.of_nat n<=?102)) eqn:L;
 cbn[option_map];try reflexivity;
 repeat match goal with H:andb _ _=true|-_=>apply andb_true_iff in H;destruct H end;
 repeat match goal with H:Z.leb _ _=true|-_=>apply Z.leb_le in H end;
 rewrite Nat2Z.inj_sub by lia;reflexivity.
Qed.
Lemma source_hex_four a b c d : option_map Z.of_nat(Scan.hex4 a b c d)=
 hexScalar4 (Z.of_nat a)(Z.of_nat b)(Z.of_nat c)(Z.of_nat d).
Proof.
 unfold Scan.hex4,hexScalar4;rewrite <-!source_hex_digit.
 destruct(Scan.hexVal a), (Scan.hexVal b), (Scan.hexVal c), (Scan.hexVal d);
 cbn[option_map];try reflexivity;rewrite !Nat2Z.inj_add,!Nat2Z.inj_mul;reflexivity.
Qed.
Print Assumptions source_hex_four.
End AguaLFrontSourceHex.
