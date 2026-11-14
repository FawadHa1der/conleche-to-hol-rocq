(** All actual sub_bit branches return one of the five record-mask bits,
    or zero. The bound holds for arbitrary incoming kind and key words. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontSubBitCode AguaLFrontSubBitValue.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontSubBitCode AguaLFrontSubBitValue.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSubBitBounds.
Lemma bit_value_bound entries key:Forall(fun pair=>(snd pair<32)%nat)entries ->(bitValue entries key<32)%nat.
Proof.
 intro Bounds;induction entries as[|[entry bit]rest IH];[cbn;lia|].
 inversion Bounds;subst;cbn[bitValue];destruct(Nat.eqb key entry);[assumption|apply IH;assumption].
Qed.
Theorem sub_bit_natural_bound kind key:(subBitNatural kind key<32)%nat.
Proof.
 unfold subBitNatural;repeat match goal with|-context[if ?test then _ else _]=>destruct test end;
 try lia;apply bit_value_bound;repeat constructor;cbn;lia.
Qed.
Theorem sub_bit_unsigned m kind key:U(subBitValue m kind key)=
 Z.of_nat(subBitNatural(Z.to_nat(U kind))(Z.to_nat(U key))).
Proof.
 rewrite sub_bit_value;apply word_constant_value;pose proof(sub_bit_natural_bound(Z.to_nat(U kind))(Z.to_nat(U key)));
 unfold wordModulus;lia.
Qed.
End AguaLFrontSubBitBounds.
Print Assumptions AguaLFrontSubBitBounds.sub_bit_unsigned.
