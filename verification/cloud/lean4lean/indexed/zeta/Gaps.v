(** The first singleton gap and the mixed-input relaxation.
    At budget three, 3 and 5 each occur but cannot share one graph.
    At budget six the old necessary test therefore leaves a false
    positive at 14. *)
From Stdlib Require Import List Arith Bool Lia NArith.
From Joint Require Import ComposeData.
From Slots Require Import Implement Peak.
From Forty Require Hole Distinct.
From Zeta Require Import Enumerate.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Lemma more c b xs : c<=b -> test c xs=true -> test b xs=true.
Proof.
  intros le hit. apply exact in hit as (gs & ok & spent & seen).
  apply exact. exists gs. split;[exact ok|]. split;[lia|exact seen].
Qed.

Example incompatible :
  test 3 [3]=true /\ test 3 [5]=true /\ test 3 [3;5]=false /\ test 4 [3;5]=true.
Proof. vm_compute. repeat split. Qed.

Theorem pair c : test c [3;5]=true <-> 4<=c.
Proof.
  destruct incompatible as (_ & _ & no & yes).
  split.
  - intro hit. apply Nat.nlt_ge. intro lt.
    pose proof (@more c 3 _ ltac:(lia) hit). congruence.
  - intro le. exact (@more _ _ _ le yes).
Qed.

Theorem relaxed : Hole.feasible 6 14 /\ forall fuel,Hole.possible fuel 6 14%N=true.
Proof.
  assert (fits:Hole.feasible 6 14) by (apply (@Hole.blend 6 14 3);vm_compute;lia).
  split;[assumption|intro fuel]. exact (@Hole.sound fuel 6 14 fits).
Qed.

(** Evaluate each budget's complete frontier once. *)
Definition check c :=
  let states:=frontier c c c in
  forallb (fun d=>Bool.eqb (existsb (contains [d]) states)
                           (negb ((c=?6) && (d=?14)))) (seq 1 (peak c)).

Example audit : forallb check (seq 0 7)=true.
Proof. vm_compute. reflexivity. Qed.

Lemma bounds c d : test c [d]=true -> 1<=d /\ d<=peak c.
Proof.
  intro yes. apply exact in yes as (gs & ok & cost & all).
  assert (hit:In d (scores gs)) by (apply all;now left).
  split.
  - clear -hit. induction gs as [|w gs ih];[contradiction|].
    cbn [scores] in hit. apply in_app_or in hit as [old|[<-|[]]];[now apply ih|lia].
  - exact (Hole.upper (@Distinct.necessary gs d c ok hit cost)).
Qed.

Theorem spectrum c d : c<=6 ->
  (test c [d]=true <-> 1<=d /\ d<=peak c /\ (c=6 -> d<>14)).
Proof.
  intro small. pose proof audit as observed. apply forallb_forall with (x:=c) in observed.
  2: { apply in_seq;lia. }
  assert (agree:1<=d -> d<=peak c -> (test c [d]=true <-> (c=6 -> d<>14))).
  { intros lo hi. unfold check in observed. apply forallb_forall with (x:=d) in observed.
    2: { apply in_seq;lia. }
    rewrite Bool.eqb_true_iff in observed. unfold test,run. rewrite observed.
    rewrite negb_true_iff,andb_false_iff,!Nat.eqb_neq. lia. }
  split.
  - intro hit. destruct (@bounds c d hit) as [lo hi].
    exact (conj lo (conj hi (proj1 (agree lo hi) hit))).
  - intros (lo & hi & ok). now apply agree.
Qed.

Example close : test 7 [14]=true.
Proof.
  apply exact. exists [[3;1];[2;2];[1;1];[0];[]].
  split;[repeat constructor;lia|]. split;[constructor|].
  intros d [<-|[]]. cbn. tauto.
Qed.

Theorem fourteen c : test c [14]=true <-> 7<=c.
Proof.
  split.
  - intro hit. apply Nat.nlt_ge. intro lt.
    pose proof (@more c 6 _ ltac:(lia) hit) as bad.
    apply spectrum in bad as (_ & _ & gap);[now apply gap|constructor].
  - intro le. exact (@more _ _ _ le close).
Qed.

Theorem false_positive : forall fuel,
  Hole.possible fuel 6 14%N=true /\
  ~exists gs,valid gs /\ expense gs<=6 /\ In 14 (scores gs).
Proof.
  intro fuel. split;[apply (proj2 relaxed)|].
  intros (gs & ok & paid & got).
  assert (accept:test 6 [14]=true).
  { apply exact. exists gs. split;[assumption|]. split;[assumption|]. now intros d [<-|[]]. }
  apply fourteen in accept. lia.
Qed.

Print Assumptions more.
Print Assumptions incompatible.
Print Assumptions pair.
Print Assumptions relaxed.
Print Assumptions audit.
Print Assumptions bounds.
Print Assumptions spectrum.
Print Assumptions close.
Print Assumptions fourteen.
Print Assumptions false_positive.
