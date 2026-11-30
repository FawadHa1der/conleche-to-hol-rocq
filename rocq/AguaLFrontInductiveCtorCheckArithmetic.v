(** Source-sized constructor counts and exact finite-word comparisons. The
    eighteen-digit bounds originate in the checked parser, not raw word casts. *)
From Stdlib Require Import ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words ScanTypes AguaLFrontSourcePayloadNatural AguaLFrontInductiveCtorLimits
 AguaLFrontInductiveCtorVector.
Import X64Words ScanTypes AguaLFrontSourcePayloadNatural AguaLFrontInductiveCtorLimits AguaLFrontInductiveCtorVector.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveCtorCheckArithmetic.
Lemma natural_value_word n:Z.of_nat n<wordModulus->NaturalValue(W(Z.of_nat n))n.
Proof. intros Bound Accepted;rewrite U_W,Z.mod_small by lia;apply Nat2Z.id. Qed.
Lemma natural_words_equal n m:Z.of_nat n<wordModulus->Z.of_nat m<wordModulus->
 W(Z.of_nat n)=W(Z.of_nat m)->n=m.
Proof. intros N M Equal;apply(f_equal U)in Equal;rewrite !U_W,!Z.mod_small in Equal by lia;lia. Qed.
Lemma ctor_fields_sum_bound params record:Z.of_nat params<1000000000000000000->CtorLimits record->
 Z.of_nat(params+ctorNumFields record)<wordModulus.
Proof. intros Params Limits;destruct(ctor_limits_arithmetic record Limits)as[_ Fields];rewrite Nat2Z.inj_add;unfold wordModulus;lia. Qed.
Lemma natural_words_add n m:add(W(Z.of_nat n))(W(Z.of_nat m))=W(Z.of_nat(n+m)).
Proof.
 unfold add;rewrite !U_W,W_add_mod,Nat2Z.inj_add.
 apply U_injective;rewrite !U_W;apply Zplus_mod_idemp_r.
Qed.
Lemma ctor_fields_exact params record depth:Z.of_nat params<1000000000000000000->CtorLimits record->
 Z.of_nat depth<wordModulus->eqb(add(W(Z.of_nat params))(W(Z.of_nat(ctorNumFields record))))(W(Z.of_nat depth))=true->
 (params+ctorNumFields record=depth)%nat.
Proof.
 intros Params Limits Depth Equal;apply eqb_spec in Equal;rewrite natural_words_add in Equal.
 eapply natural_words_equal;[exact(ctor_fields_sum_bound params record Params Limits)|exact Depth|exact Equal].
Qed.
Lemma ctor_address_word base index:add base(mul(W 10)(W(Z.of_nat index)))=ctorAddress base index.
Proof.
 apply U_injective;rewrite add_unsigned,mul_unsigned;change(U(W 10))with 10.
 unfold ctorAddress;rewrite !U_W,Zmult_mod_idemp_r,Zplus_mod_idemp_r;reflexivity.
Qed.
End AguaLFrontInductiveCtorCheckArithmetic.
Print Assumptions AguaLFrontInductiveCtorCheckArithmetic.ctor_fields_exact.
Print Assumptions AguaLFrontInductiveCtorCheckArithmetic.ctor_address_word.
