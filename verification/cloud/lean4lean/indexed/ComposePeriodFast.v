(** The five residues of the affine period give a binary evaluator.
    Its only dynamic-programming calls are on sizes below 15. *)
From Stdlib Require Import Arith NArith Lia.
From Joint Require Import ComposeOpt ComposePeriod.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Definition coefficient (r:nat) :=
  match r with 0=>283 | 1=>376 | 2=>496 | 3=>640 | _=>850 end.

Lemma scale r : r<5 -> coefficient r=3*peak (15+r)+4.
Proof.
  intros lt. destruct r as [|[|[|[|[|r]]]]];try lia;vm_compute;reflexivity.
Qed.

Definition fast n :=
  if n<?15 then N.of_nat (peak n) else
  let q:=N.of_nat ((n-15)/5) in
  let c:=N.of_nat (coefficient ((n-15) mod 5)) in
  ((4^q*c-4)/3)%N.

Theorem exact n : fast n=N.of_nat (peak n).
Proof.
  unfold fast. destruct (Nat.ltb_spec n 15) as [small|large];[reflexivity|].
  apply N2Nat.inj.
  rewrite N2Nat.inj_div,N2Nat.inj_sub,N2Nat.inj_mul,N2Nat.inj_pow,!Nat2N.id.
  change (N.to_nat 4) with 4. change (N.to_nat 3) with 3.
  pose proof (Nat.div_mod (n-15) 5 ltac:(lia)) as dec.
  set (r:=(n-15) mod 5) in *. set (q:=(n-15)/5) in *.
  rewrite (scale (r:=r) ltac:(unfold r;apply Nat.mod_upper_bound;lia)).
  rewrite <-geometric by lia.
  replace (15+r+5*q) with n by lia.
  replace (3*peak n+4-4) with (peak n*3) by lia. apply Nat.div_mul. lia.
Qed.

Lemma thousand : fast 1000=((283*4^197-4)/3)%N.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions scale.
Print Assumptions exact.
Print Assumptions thousand.
