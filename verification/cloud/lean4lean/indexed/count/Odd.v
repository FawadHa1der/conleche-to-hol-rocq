(** Sufficient pruning criterion for tighter, externally proved bounds.
    The numbers in this file alone make no assumption on the target. *)
From Stdlib Require Import List Arith Lia NArith Sorting.Sorted.
From Count Require Import Chain Normal Search.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition divisor (k:nat) : N :=
  match k with
  | 0=>1%N | 1=>2%N | 2=>3%N | 3=>5%N
  | S (S (S (S m)))=>(9*2^N.of_nat m)%N
  end.

Definition low (k:nat) (target:N) := ((target+divisor k-1)/divisor k)%N.

Fixpoint bounds n target :=
  match n with 0=>[] | S k=>low k target::bounds k target end.

Definition fast n target := visit target (bounds n target) [1%N].

Lemma divisor_pos k : (0<divisor k)%N.
Proof.
  destruct k as [|[|[|[|k]]]];cbn [divisor];try reflexivity.
  pose proof (N.pow_nonzero 2 (N.of_nat k) ltac:(discriminate)). lia.
Qed.

Lemma low_le k target z : (low k target<=z)%N <-> (target<=divisor k*z)%N.
Proof.
  pose proof (divisor_pos k). unfold low.
  split;intro bound.
  - destruct (N.le_gt_cases target (divisor k*z)) as [yes|no];[exact yes|].
    assert (bad:(N.succ z<=(target+divisor k-1)/divisor k)%N).
    { apply N.div_le_lower_bound;[lia|]. rewrite N.mul_succ_r. lia. }
    lia.
  - apply N.lt_succ_r. apply N.Div0.div_lt_upper_bound.
    rewrite N.mul_succ_r. lia.
Qed.

(** The pruning hypothesis needs to hold only for successful suffixes.
    Each step follows one witness from Search.choice and uses the bound
    for the child, preserving every remaining continuation. *)
Theorem prune target n :
  (forall t k,StronglySorted gt t -> Search.current target k t=true ->
      (low k target<=N.of_nat (hd 0%nat t))%N) ->
  Search.test n target=true -> fast n target=true.
Proof.
  intro envelope.
  enough (all:forall t,StronglySorted gt t -> current target n t=true ->
    visit target (bounds n target) (map N.of_nat t)=true).
  { exact (all [1] ltac:(repeat constructor)). }
  induction n as [|n ih];intros t sorted yes;[exact yes|].
  apply (choice target n sorted) in yes as [hit|(u & v & hu & hv & strict & range & go)].
  - cbn [bounds visit]. now rewrite head,hit,N.eqb_refl.
  - assert (order:StronglySorted gt ((u+v)::t)).
    { destruct t as [|x t];[contradiction|]. now apply above. }
    pose proof (envelope _ n order go) as bound. cbn [hd] in bound.
    cbn [bounds visit]. rewrite first. right. apply (@pair_spec _ _ _ _ sorted).
    exists u,v. split;[assumption|]. split;[assumption|].
    split;[rewrite head;split;[apply N.max_lub_iff|];lia|exact (ih _ order go)].
Qed.

Print Assumptions divisor_pos.
Print Assumptions low_le.
Print Assumptions prune.
