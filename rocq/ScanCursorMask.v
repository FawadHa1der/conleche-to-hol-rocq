(** UInt32 mask preservation for arbitrary source slot dictionaries. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanCursorNumNameWord.
Unset Implicit Arguments.
Module ScanCursorMask.
Lemma lor_power:forall a b bits,0<bits->a<Nat.pow 2 bits->b<Nat.pow 2 bits->
 Nat.lor a b<Nat.pow 2 bits.
Proof.
 intros a b bits positive a_bound b_bound.
 destruct(Nat.eq_dec a 0)as[zero|a_nonzero];[subst a;rewrite Nat.lor_0_l;assumption|].
 destruct(Nat.eq_dec b 0)as[zero|b_nonzero];[subst b;rewrite Nat.lor_0_r;assumption|].
 destruct(Nat.eq_dec(Nat.lor a b)0)as[zero|nonzero].
 - rewrite zero;pose proof(Nat.pow_nonzero 2 bits ltac:(lia));lia.
 - apply(Nat.log2_lt_pow2(Nat.lor a b)bits ltac:(lia)).
   rewrite Nat.log2_lor;apply Nat.max_lub_lt.
   + apply(Nat.log2_lt_pow2 a bits ltac:(lia));assumption.
   + apply(Nat.log2_lt_pow2 b bits ltac:(lia));assumption.
Qed.
Lemma u32_update:forall seen bit,seen<Nat.pow 2 32->bit<Nat.pow 2 32->
 ScanCursorNumNameWord.u32(Nat.lor seen bit)=Nat.lor seen bit/\Nat.lor seen bit<Nat.pow 2 32.
Proof.
 intros seen bit left right;pose proof(lor_power seen bit 32 ltac:(lia)left right)as bound.
 split;[unfold ScanCursorNumNameWord.u32;apply Nat.mod_small|];assumption.
Qed.
Lemma source_literal:forall bit,bit<=2047->bit<Nat.pow 2 32.
Proof.
 intros bit small;assert(power:2048<=Nat.pow 2 32).
 { replace 2048 with(Nat.pow 2 11)by reflexivity;apply Nat.pow_le_mono_r;lia. }
 lia.
Qed.
End ScanCursorMask.
Print Assumptions ScanCursorMask.u32_update.
