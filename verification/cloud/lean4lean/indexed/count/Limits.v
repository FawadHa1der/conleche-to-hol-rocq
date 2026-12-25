(** The relevant prices are the last affordable expansion count
    and the first unaffordable one. These refer to forwarding rounds,
    independently of what the released continuation does. *)
From Stdlib Require Import List Arith Lia NArith.
From LeanPort Require Import WhnfPolicy.
From Count Require Import Chain.
From Count Require Certificate Search Spectrum.
Set Implicit Arguments.
Local Unset Lia Cache.

Theorem decide n d : Search.test n (N.of_nat (S d))=true <-> Spectrum.possible n d.
Proof. rewrite Search.search,Spectrum.exact. reflexivity. Qed.

Lemma more m n d : m<=n -> fits m d -> fits n d.
Proof. intros le (t & ok & len & mem). exists t. split;[assumption|]. split;[lia|assumption]. Qed.

Theorem minimum m d z : N.of_nat (S d)=z -> Search.test m z=false -> fits (S m) d ->
  forall n,Spectrum.possible n d <-> S m<=n.
Proof.
  intros <- no yes n. rewrite Spectrum.exact. split.
  - intro pos. destruct (le_dec n m) as [le|gt];[|lia].
    pose proof (@more n m d le pos) as bad. apply Search.search in bad. congruence.
  - intro enough. exact (@more _ _ d enough yes).
Qed.

Lemma normal_cost : N.of_nat normal_whnf_rounds=100000%N.
Proof. vm_compute. reflexivity. Qed.
Lemma eager_cost : N.of_nat eager_whnf_rounds=1000000%N.
Proof. vm_compute. reflexivity. Qed.

Lemma previous c z : N.of_nat c=z -> (0<z)%N -> N.of_nat (S (Nat.pred c))=z.
Proof. intros <- pos. destruct c;[inversion pos|reflexivity]. Qed.

Theorem ordinary :
  Search.test 19 100000%N=false -> Search.test 19 100001%N=false ->
  forall n,
   (Spectrum.possible n (Nat.pred normal_whnf_rounds) <-> 20<=n) /\
   (Spectrum.possible n normal_whnf_rounds <-> 20<=n).
Proof.
  intros a b n.
  pose proof (@previous _ _ normal_cost eq_refl) as prev.
  assert (next':N.of_nat (S normal_whnf_rounds)=100001%N).
  { rewrite Nat2N.inj_succ,normal_cost. reflexivity. }
  split.
  - exact (@minimum _ _ _ prev a (@Certificate.predecessor _ prev) n).
  - exact (@minimum _ _ _ next' b (@Certificate.hundred _ next') n).
Qed.

Theorem eager :
  Search.test 22 1000000%N=false -> Search.test 22 1000001%N=false ->
  (forall n,Spectrum.possible n (Nat.pred eager_whnf_rounds) <-> 23<=n) /\
  (forall n,Spectrum.possible n eager_whnf_rounds -> 23<=n) /\
  (forall n,24<=n -> Spectrum.possible n eager_whnf_rounds).
Proof.
  intros a b.
  pose proof (@previous _ _ eager_cost eq_refl) as prev.
  assert (next':N.of_nat (S eager_whnf_rounds)=1000001%N).
  { rewrite Nat2N.inj_succ,eager_cost. reflexivity. }
  split;[exact (@minimum _ _ _ prev a (@Certificate.million _ prev))|].
  split.
  - intros n ok. destruct (le_dec n 22) as [le|gt];[|lia].
    apply Spectrum.exact in ok. pose proof (@more _ _ _ le ok) as impossible.
    apply Search.search in impossible. rewrite next',b in impossible. discriminate.
  - intros n le. apply Spectrum.exact. exact (@more 24 n _ le (@Certificate.successor _ next')).
Qed.

Print Assumptions decide.
Print Assumptions more.
Print Assumptions minimum.
Print Assumptions normal_cost.
Print Assumptions eager_cost.
Print Assumptions previous.
Print Assumptions ordinary.
Print Assumptions eager.
