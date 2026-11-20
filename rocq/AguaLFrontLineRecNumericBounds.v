(** Every nonzero actual numeric slot result bounds both its original key
    and its numeric span. This supplies line_rec's payload-read safety and
    cursor progress without a supplied successful reader observation. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontMatchSafe AguaLFrontSkipCode AguaLFrontNumEndCode
 AguaLFrontNumEndBounds AguaLFrontSlotNatCode.
Import ListNotations X64Words AguaL AguaLFrontMatchSafe AguaLFrontSkipCode AguaLFrontNumEndCode
 AguaLFrontNumEndBounds AguaLFrontSlotNatCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontLineRecNumericBounds.
Local Opaque word byte U W B UB add.
Lemma num_end_outside m index:U(len8 m 243)<=U index->numEndValue m index=index.
Proof.
 intro Outside;unfold numEndValue,skipValue;assert(Test:(U index<?U(len8 m 243))=false)by(apply Z.ltb_ge;exact Outside).
 rewrite Test,Z.eqb_refl;reflexivity.
Qed.
Theorem slot_nat_interval m position start:eqb(slotNatValue m position start)(W 0)=false->
 U position<U(slotNatValue m position start)/\
 U start<U(slotNatValue m position start)<=Z.of_nat(List.length(bytes m 243)).
Proof.
 unfold slotNatValue;destruct(U(numEndValue m start)=?U start)eqn:Same;[rewrite eqb_refl;discriminate|].
 destruct(U position<?U(numEndValue m start))eqn:Progress;[|rewrite eqb_refl;discriminate].
 intro Nonzero;apply Z.eqb_neq in Same;apply Z.ltb_lt in Progress.
 assert(Inside:U start<U(len8 m 243)).
 { destruct(Z_lt_ge_dec(U start)(U(len8 m 243)));[assumption|].
   rewrite(num_end_outside m start ltac:(lia))in Same;contradiction. }
 pose proof(num_end_word_bounds m start Inside);pose proof(len8_no_larger m 243);split;lia.
Qed.
End AguaLFrontLineRecNumericBounds.
Print Assumptions AguaLFrontLineRecNumericBounds.slot_nat_interval.
