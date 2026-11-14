(** The actual scalar decoder is exactly the pinned library's one-character
    list decoder, including byte count and all invalid-prefix cases. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import AguaLFrontUtf8CharScalar AguaLFrontSourceUtf8CharChecked
  ScanUtf8ByteClass ScanUtf8Checked ScanUtf8List.
Import ListNotations AguaLFrontUtf8CharScalar AguaLFrontSourceUtf8CharChecked.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceUtf8CharScalar.
Definition scalarReadout result:=option_map(fun '(cp,size)=>(Z.to_nat cp,Z.to_nat size))result.
Lemma ofnat_ltb a b : (Z.of_nat a<?Z.of_nat b)=Nat.ltb a b.
Proof.
  destruct(Z.of_nat a<?Z.of_nat b)eqn:Z,(Nat.ltb a b)eqn:N;try reflexivity;
    apply Z.ltb_lt in Z||apply Z.ltb_ge in Z;apply Nat.ltb_lt in N||apply Nat.ltb_ge in N;lia.
Qed.
Theorem char_scalar_source input : Forall(fun c=>(c<256)%nat)input ->
  scalarReadout(charScalar input)=ScanUtf8List.step input.
Proof.
  intro Bytes;destruct input as[|a rest];[reflexivity|].
  inversion Bytes as[|? ? A Tail];subst.
  unfold charScalar,ScanUtf8List.step;rewrite ScanUtf8ByteClass.first_range by exact A.
  replace(Z.of_nat a<?128)with(Nat.ltb a 128)by(symmetry;apply(ofnat_ltb a 128)).
  replace(Z.of_nat a<?194)with(Nat.ltb a 194)by(symmetry;apply(ofnat_ltb a 194)).
  replace(Z.of_nat a<?224)with(Nat.ltb a 224)by(symmetry;apply(ofnat_ltb a 224)).
  replace(Z.of_nat a<?240)with(Nat.ltb a 240)by(symmetry;apply(ofnat_ltb a 240)).
  replace(Z.of_nat a<?245)with(Nat.ltb a 245)by(symmetry;apply(ofnat_ltb a 245)).
  destruct(Nat.ltb a 128)eqn:Ascii.
  - cbn[scalarReadout option_map];rewrite Nat2Z.id;reflexivity.
  - apply Nat.ltb_ge in Ascii;destruct(Nat.ltb a 192)eqn:Low.
    + apply Nat.ltb_lt in Low;rewrite(proj2(Nat.ltb_lt a 194)ltac:(lia));reflexivity.
    + apply Nat.ltb_ge in Low;destruct(Nat.ltb a 224)eqn:Two.
      * apply Nat.ltb_lt in Two;destruct(Nat.ltb a 194)eqn:Overlong.
        -- apply Nat.ltb_lt in Overlong;destruct rest as[|b rest];[reflexivity|].
           rewrite char2_low by lia;reflexivity.
        -- apply Nat.ltb_ge in Overlong;destruct rest as[|b rest];[reflexivity|].
           inversion Tail as[|? ? B More];subst.
           pose proof(char2_checked a b ltac:(lia)B)as Checked.
           repeat first[progress cbn zeta in Checked|match type of Checked with context[if ?test then _ else _]=>destruct test eqn:? end];
             rewrite <-Checked;reflexivity.
      * apply Nat.ltb_ge in Two;rewrite(proj2(Nat.ltb_ge a 194)ltac:(lia));destruct(Nat.ltb a 240)eqn:Three.
        -- apply Nat.ltb_lt in Three;destruct rest as[|b rest];[reflexivity|];destruct rest as[|c rest];[reflexivity|].
           inversion Tail as[|? ? B More];subst;inversion More as[|? ? C Last];subst.
           pose proof(char3_checked a b c B C)as Checked.
           repeat first[progress cbn zeta in Checked|match type of Checked with context[if ?test then _ else _]=>destruct test eqn:? end];
             rewrite <-Checked;reflexivity.
        -- apply Nat.ltb_ge in Three;destruct(Nat.ltb a 248)eqn:Four.
           ++ apply Nat.ltb_lt in Four;destruct(Nat.ltb a 245)eqn:High.
              ** apply Nat.ltb_lt in High;destruct rest as[|b rest];[reflexivity|];destruct rest as[|c rest];[reflexivity|];destruct rest as[|d rest];[reflexivity|].
                 inversion Tail as[|? ? B More];subst;inversion More as[|? ? C Last];subst;inversion Last as[|? ? D Final];subst.
                 pose proof(char4_checked a b c d B C D)as Checked.
                 repeat first[progress cbn zeta in Checked|match type of Checked with context[if ?test then _ else _]=>destruct test eqn:? end];
                   rewrite <-Checked;reflexivity.
              ** apply Nat.ltb_ge in High;destruct rest as[|b rest];[reflexivity|];destruct rest as[|c rest];[reflexivity|];destruct rest as[|d rest];[reflexivity|].
                 rewrite char4_high by lia;reflexivity.
           ++ apply Nat.ltb_ge in Four;rewrite(proj2(Nat.ltb_ge a 245)ltac:(lia));reflexivity.
Qed.
Print Assumptions char_scalar_source.
End AguaLFrontSourceUtf8CharScalar.
