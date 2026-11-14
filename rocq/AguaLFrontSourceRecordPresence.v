(** Exact two-field provenance facts for const and str records. *)
From Stdlib Require Import Arith.PeanoNat.
Unset Implicit Arguments.
Module AguaLFrontSourceRecordPresence.
Lemma one_preserves_two seen:Nat.land(Nat.lor seen 1)2=Nat.land seen 2.
Proof. rewrite Nat.land_lor_distr_l;change(Nat.lor(Nat.land seen 2)0=Nat.land seen 2);apply Nat.lor_0_r. Qed.
Lemma two_present seen:Nat.land(Nat.lor seen 2)2=2.
Proof. apply Nat.bits_inj;intro n;rewrite Nat.land_spec,Nat.lor_spec;destruct(Nat.testbit seen n),(Nat.testbit 2 n);reflexivity. Qed.
Lemma required_three seen:Nat.land seen 3=3 ->Nat.land seen 2=2.
Proof.
 intro Required;replace 2 with(Nat.land 3 2)at 1 by reflexivity.
 rewrite Nat.land_assoc,Required;reflexivity.
Qed.
End AguaLFrontSourceRecordPresence.
Print Assumptions AguaLFrontSourceRecordPresence.required_three.
