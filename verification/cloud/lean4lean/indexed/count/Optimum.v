(** Soundness of tighter pruning and the remaining eager threshold.
    This layer is independent of the generated LeanPort objects.
    Spectrum.exact transfers the result to public declaration counts. *)
From Stdlib Require Import List Arith Lia NArith Sorting.Sorted.
From Count Require Import Chain.
From Count Require Search Odd Envelope Certificate.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Lemma special d k t : Envelope.rough d -> StronglySorted gt t ->
  Envelope.reach d k t ->
  (Odd.low k (N.of_nat d)<=N.of_nat (hd 0%nat t))%N.
Proof.
  intros prime sorted yes. apply Odd.low_le.
  destruct k as [|[|[|[|k]]]].
  - apply Envelope.zero in yes. cbn [Odd.divisor]. lia.
  - destruct (Envelope.one sorted yes) as [eq|sum];cbn [Odd.divisor];[lia|].
    pose proof (Envelope.twice sorted sum). lia.
  - pose proof (Envelope.final2 sorted prime yes). cbn [Odd.divisor]. lia.
  - pose proof (Envelope.final3 sorted prime yes). cbn [Odd.divisor]. lia.
  - pose proof (@Envelope.ceiling d k t sorted prime yes) as cap.
    change (N.of_nat d<=N.of_nat 9 * (N.of_nat 2 ^ N.of_nat k) * N.of_nat (hd 0%nat t))%N.
    rewrite <-Nat2N.inj_pow,<- !Nat2N.inj_mul. lia.
Qed.

Theorem prune d n : Envelope.rough d ->
  Search.test n (N.of_nat d)=true -> Odd.fast n (N.of_nat d)=true.
Proof. intro good. apply Odd.prune. intros. now apply special. Qed.

Lemma odd_goal d : N.of_nat d=1000001%N -> Envelope.rough d.
Proof.
  intro eq. unfold Envelope.rough. repeat split;intros z bad;
    rewrite bad,Nat2N.inj_mul in eq;
    change (N.of_nat 2) with 2%N in * || idtac;
    change (N.of_nat 3) with 3%N in * || idtac;
    change (N.of_nat 5) with 5%N in * || idtac;lia.
Qed.

Theorem threshold : Odd.fast 23 1000001%N=false ->
  forall n d,N.of_nat (S d)=1000001%N -> (fits n d <-> 24<=n).
Proof.
  intros no n d eq. split.
  - intros (t & chain' & len & mem). destruct (le_dec 24 n);[assumption|].
    assert (short:fits 23 d) by (exists t;split;[assumption|];split;[lia|assumption]).
    apply Search.search in short. pose proof (@prune (S d) 23 (@odd_goal _ eq) short) as bad.
    rewrite eq,no in bad. discriminate.
  - intro le. destruct (@Certificate.successor d eq) as (t & good & size & hit).
    exists t. split;[assumption|]. split;[lia|assumption].
Qed.

Print Assumptions special.
Print Assumptions prune.
Print Assumptions odd_goal.
Print Assumptions threshold.
