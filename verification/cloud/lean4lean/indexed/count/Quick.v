(** Replacing the last two search levels by a membership test.
    For a target with no factors 2, 3, 5 the only endpoint of a
    two-step path is a singleton, a pair sum or a triple sum. *)
From Stdlib Require Import List Bool Arith NArith Lia Sorting.Sorted.
From Count Require Import Chain Search Normal Odd.
From Count Require Envelope Optimum Trio.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Fixpoint walk (target lower:N) (bs stack:list N) :=
  match bs with
  | [_;_]=>Trio.trio target lower stack
  | []=>N.eqb (hd 0%N stack) target
  | lo::tail=>let top:=hd 0%N stack in
    if N.eqb top target then true else
    pairs (N.max lo (N.succ top)) target (fun z=>walk target lower tail (z::stack)) stack
  end.

Definition quick n target := walk target (low 2 target) (bounds n target) [1%N].

Lemma reduce target k stack :
  walk target (low 2 target) (bounds (3+k) target) stack =
  let top:=hd 0%N stack in
  if N.eqb top target then true else
  pairs (N.max (low (2+k) target) (N.succ top)) target
    (fun z=>walk target (low 2 target) (bounds (2+k) target) (z::stack)) stack.
Proof. reflexivity. Qed.

Lemma pair_bounds x : bounds 2 x=limits 2 x.
Proof.
  change ([(x+2-1)/2;(x+1-1)/1]%N = [N.div2 (N.succ x);x]).
  replace (x+2-1)%N with (N.succ x) by lia. replace (x+1-1)%N with x by lia.
  rewrite N.div_1_r,N.div2_div. reflexivity.
Qed.

Lemma tighten d k t : Envelope.rough d -> StronglySorted gt t ->
  visit (N.of_nat d) (bounds (2+k) (N.of_nat d)) (map N.of_nat t)=true ->
  walk (N.of_nat d) (low 2 (N.of_nat d)) (bounds (2+k) (N.of_nat d)) (map N.of_nat t)=true.
Proof.
  induction k as [|k ih] in t|-*;intros prime sorted hit.
  - change (visit (N.of_nat d) (bounds 2 (N.of_nat d)) (map N.of_nat t)=true) in hit.
    rewrite pair_bounds in hit. exact (@Trio.finish t d sorted prime hit).
  - replace (2+S k) with (3+k) in * by lia. rewrite reduce.
    change (visit (N.of_nat d) (low (2+k) (N.of_nat d)::bounds (2+k) (N.of_nat d))
      (map N.of_nat t)=true) in hit. cbn [visit] in hit.
    rewrite first in hit. rewrite first.
    destruct hit as [eq|step];[now left|]. right.
    apply (@pair_spec _ _ _ _ sorted) in step as (u & v & i & j & range & go).
    apply (@pair_spec _ _ _ _ sorted). exists u,v. split;[exact i|]. split;[exact j|].
    split;[exact range|]. apply (@ih ((u+v)::t) prime);[|exact go].
    destruct t as [|x t];[contradiction|]. apply above;[exact sorted|].
    destruct range as [bound _]. apply N.max_lub_iff in bound as [_ lt].
    rewrite head in lt. cbn [hd] in lt. lia.
Qed.

Theorem exclude n target : quick (2+n) target=false ->
  (forall d,N.of_nat d=target -> Envelope.rough d) ->
  fast (2+n) target=false.
Proof.
  intros quick_no every. destruct (fast (2+n) target) eqn:yes;[|reflexivity].
  pose proof (every (N.to_nat target) (N2Nat.id target)) as rough.
  pose proof (@tighten (N.to_nat target) n [1] rough ltac:(repeat constructor)) as ok.
  rewrite N2Nat.id in ok. specialize (ok yes). change (quick (2+n) target=true) in ok. congruence.
Qed.

Print Assumptions reduce.
Print Assumptions pair_bounds.
Print Assumptions tighten.
Print Assumptions exclude.
