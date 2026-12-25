(** Equality between successive unmetered depth sweeps may be
    temporary. Equality between successive beta budgets *after*
    let saturation is permanent, and detects the exact cutoff. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax.
From Peel Require Import Strip.
From Live Require Metadata.
From Zeta Require Sweep Refinement.
From Total Require Grade.
From Beta Require Batch.
From Relay Require Import Segment.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Lemma pass i ty v b flag :
  prefix (ELet i ty v b flag)=EMData (prefix (instantiate b v)).
Proof. unfold prefix. rewrite Grade.contract. reflexivity. Qed.

Lemma skip y k :
  Batch.reduce (count (prefix y)+k) y=
  Metadata.layers (count (prefix y)) (Batch.reduce k (bare (prefix y))).
Proof.
  remember (count (prefix y)) as d eqn:cost.
  induction d as [|d ih] in y,cost|-*.
  - destruct y;try reflexivity.
    + destruct n;reflexivity.
    + rewrite pass in cost. discriminate.
    + rewrite tag in cost. discriminate.
  - destruct y;try discriminate.
    + destruct n;discriminate.
    + rewrite pass in cost|-*. injection cost as step. exact (f_equal EMData (ih _ step)).
    + rewrite tag in cost|-*. injection cost as step. exact (f_equal EMData (ih _ step)).
Qed.

Lemma base y : done 0 y=prefix y.
Proof. apply zero. reflexivity. Qed.

Lemma next n y :
  done (S n) y=match Batch.next (bare (prefix y)) with
  | None=>prefix y
  | Some z=>Metadata.layers (count (prefix y)) (EMData (done n z))
  end.
Proof.
  unfold done at 1. cbn [limit].
  destruct (Batch.next (bare (prefix y))) as [z|] eqn:hit;[|apply base].
  rewrite <-Nat.add_succ_r,skip. cbn [Batch.reduce]. now rewrite hit.
Qed.

Lemma height h y : count (Metadata.layers h y)=h+count y.
Proof. induction h;[reflexivity|]. now apply f_equal with (f:=S) in IHh. Qed.

Lemma drop h y : bare (Metadata.layers h y)=bare y.
Proof. induction h;[reflexivity|exact IHh]. Qed.

Definition terminal y := Batch.next (bare y)=None.

Lemma cutoff n y : terminal (done n y) <-> limit (S n) y=limit n y.
Proof.
  unfold terminal. induction n as [|n ih] in y|-*.
  - rewrite base. cbn [limit]. pose proof (budget y).
    destruct (Batch.next (bare (prefix y)));[split;[discriminate|lia]|now split].
  - rewrite next. cbn [limit]. destruct (Batch.next (bare (prefix y))) as [z|] eqn:hit.
    + rewrite drop. cbn [bare]. rewrite ih. rewrite Nat.succ_inj_wd. now rewrite Nat.add_cancel_l.
    + now rewrite hit.
Qed.

Lemma equality n y : terminal (done n y) <-> done (S n) y=done n y.
Proof.
  split.
  - rewrite cutoff. unfold done. now intros ->.
  - unfold terminal. induction n as [|n ih] in y|-*.
    + rewrite next,base. destruct (Batch.next (bare (prefix y)));[|reflexivity].
      intro eq. apply (f_equal count) in eq. rewrite height in eq. cbn [count] in eq. lia.
    + rewrite (@next (S n) y),(@next n y).
      destruct (Batch.next (bare (prefix y))) as [z|] eqn:hit;[|intro;exact hit].
      rewrite drop. cbn [bare]. intro eq. apply ih.
      assert (inj:forall h a b,Metadata.layers h a=Metadata.layers h b -> a=b).
      { induction h;[trivial|]. intros a b. injection 1 as same. now apply IHh. }
      now apply inj in eq;injection eq.
Qed.

Theorem frozen n y : terminal (done n y) <->
  forall m,n<=m -> limit m y=limit n y.
Proof.
  split;[|intro all;apply cutoff;apply all;lia].
  intro stop. induction 1 as [|m le ih];[reflexivity|].
  assert (same:terminal (done m y)) by (unfold done;now rewrite ih).
  now rewrite (proj1 (cutoff m y) same).
Qed.

Theorem uniform n y k : terminal (done n y) ->
  (Batch.reduce k y=done n y <-> limit n y<=k).
Proof.
  intro stop. pose proof (proj1 (frozen n y) stop (n+k) ltac:(lia)) as same.
  unfold done. rewrite <-same. rewrite <-(@no_cap (n+k) k y ltac:(lia)). apply least.
Qed.

Theorem minimum n y k : terminal (done n y) ->
  ((forall m,k<=m -> Batch.reduce m y=Batch.reduce k y) <-> limit n y<=k).
Proof.
  intro stop. split.
  - intro all. apply (proj1 (@uniform n y k stop)).
    rewrite <-(all (k+limit n y) ltac:(lia)). apply uniform;[exact stop|lia].
  - intros le m late.
    rewrite (proj2 (@uniform n y k stop) le). apply uniform;[exact stop|lia].
Qed.

Theorem eventual y :
  (exists k,forall m,k<=m -> Batch.reduce m y=Batch.reduce k y) <->
    exists n,terminal (done n y).
Proof.
  split.
  - intros [k all]. exists k. apply equality.
    destruct (cofinal k y) as (d & kd & eq).
    destruct (cofinal (S k) y) as (e & ke & eq').
    unfold done. now rewrite <-eq,<-eq',(all d kd),(all e ltac:(lia)).
  - intros [n stop]. exists (limit n y). apply (proj2 (@minimum n y _ stop)). reflexivity.
Qed.

(** The only remaining transition after a segment is a guarded
    application. This lets a failed stop test certify live progress. *)
Lemma exposed n y : ~terminal (done n y) ->
  exists f a z,bare (done n y)=EApp f a /\ Batch.next (EApp f a)=Some z.
Proof.
  unfold terminal. induction n as [|n ih] in y|-*.
  - rewrite base.
    pose proof (proj2 (@Grade.settled (Grade.grade [] y) y) (Nat.le_refl _)) as nolet.
    fold (prefix y) in nolet.
    assert (nometa:forall w,bare (prefix y)<>EMData w).
    { generalize (prefix y). intro x. induction x;try discriminate;apply IHx. }
    destruct (bare (prefix y));try discriminate nolet;try (intro bad;exfalso;now apply bad).
    + destruct (Batch.next (EApp e1 e2)) eqn:found;[|tauto].
      intro. do 3 eexists. split;[reflexivity|exact found].
    + exfalso. exact (nometa _ eq_refl).
  - rewrite next. destruct (Batch.next (bare (prefix y))) as [v|] eqn:step.
    + rewrite drop. exact (ih v).
    + intro bad. contradiction.
Qed.


Theorem progress n y : ~terminal (done n y) ->
  count (done n y)<count (done (S n) y).
Proof.
  induction n as [|n ih] in y|-*.
  - rewrite next,base. unfold terminal.
    destruct (Batch.next (bare (prefix y)));[|tauto].
    rewrite height. cbn [count]. intros;lia.
  - rewrite (@next (S n) y),(@next n y). unfold terminal.
    destruct (Batch.next (bare (prefix y))) as [z|] eqn:step;[|tauto].
    rewrite drop,!height. cbn [bare count]. intro bad.
    specialize (ih z bad). lia.
Qed.

Theorem test n y :
  count (done (S n) y)=count (done n y) <-> terminal (done n y).
Proof.
  split;[|now intros ->%equality].
  intro same. unfold terminal. destruct (Batch.next (bare (done n y))) eqn:step;[|reflexivity].
  pose proof (@progress n y ltac:(unfold terminal;congruence)). lia.
Qed.

Print Assumptions pass.
Print Assumptions skip.
Print Assumptions base.
Print Assumptions next.
Print Assumptions height.
Print Assumptions drop.
Print Assumptions cutoff.
Print Assumptions equality.
Print Assumptions frozen.
Print Assumptions uniform.
Print Assumptions minimum.
Print Assumptions eventual.
Print Assumptions exposed.
Print Assumptions progress.
Print Assumptions test.
