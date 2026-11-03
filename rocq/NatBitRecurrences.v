(** Arithmetic form of the standard Nat bit operations used by the exact
    source WF certificates. Derived from the library's bit specifications. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat micromega.Lia.
Unset Implicit Arguments.
Module NatBitRecurrences.
Lemma mod_bit : forall a, a mod 2=Nat.b2n (Nat.testbit a 0).
Proof.
  intro a; pose proof (Nat.div_mod a 2 ltac:(lia)) as hd; pose proof (Nat.div2_odd a) as hb.
  rewrite Nat.div2_div,<-Nat.bit0_odd in hb; lia.
Qed.
Lemma land : forall a b, Nat.land a b=2*Nat.land (a/2) (b/2)+(a mod 2)*(b mod 2).
Proof.
  intros a b; pose proof (Nat.div_mod (Nat.land a b) 2 ltac:(lia)) as h.
  pose proof (Nat.shiftr_land a b 1) as hq; rewrite !Nat.shiftr_div_pow2 in hq; cbn [Nat.pow Nat.mul Nat.add] in hq.
  rewrite hq,!mod_bit,Nat.land_spec in h.
  rewrite !mod_bit; destruct (Nat.testbit a 0),(Nat.testbit b 0); cbn [Nat.b2n andb] in *; lia.
Qed.
Lemma lor : forall a b, Nat.lor a b=2*Nat.lor (a/2) (b/2)+((a mod 2)+(b mod 2)-(a mod 2)*(b mod 2)).
Proof.
  intros a b; pose proof (Nat.div_mod (Nat.lor a b) 2 ltac:(lia)) as h.
  pose proof (Nat.shiftr_lor a b 1) as hq; rewrite !Nat.shiftr_div_pow2 in hq; cbn [Nat.pow Nat.mul Nat.add] in hq.
  rewrite hq,!mod_bit,Nat.lor_spec in h.
  rewrite !mod_bit; destruct (Nat.testbit a 0),(Nat.testbit b 0); cbn [Nat.b2n orb] in *; lia.
Qed.
Lemma xor : forall a b, Nat.lxor a b=2*Nat.lxor (a/2) (b/2)+((a mod 2+b mod 2) mod 2).
Proof.
  intros a b; pose proof (Nat.div_mod (Nat.lxor a b) 2 ltac:(lia)) as h.
  pose proof (Nat.shiftr_lxor a b 1) as hq; rewrite !Nat.shiftr_div_pow2 in hq; cbn [Nat.pow Nat.mul Nat.add] in hq.
  rewrite hq,!mod_bit,Nat.lxor_spec in h.
  rewrite (mod_bit a),(mod_bit b); destruct (Nat.testbit a 0),(Nat.testbit b 0); cbn [Nat.b2n xorb] in *; cbn; exact h.
Qed.
End NatBitRecurrences.
Print Assumptions NatBitRecurrences.land.
Print Assumptions NatBitRecurrences.lor.
Print Assumptions NatBitRecurrences.xor.
