(** Separate the number of guarded beta batches from the depths
    spent crossing lets and metadata. A trailing string of metadata
    needs no budget until it hides another payable step. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker.
From Peel Require Import Strip.
From Zeta Require Sweep.
From Total Require Grade.
From Beta Require Batch.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition prefix y:=Sweep.reduce (Grade.grade [] y) y.
Fixpoint limit n y :=
  match n with
  | 0=>Grade.grade [] y
  | S m=>match Batch.next (bare (prefix y)) with
    | None=>Grade.grade [] y
    | Some z=>S (count (prefix y) + limit m z)
    end
  end.

Lemma tag y : prefix (EMData y)=EMData (prefix y).
Proof.
  unfold prefix. cbn [Grade.grade]. now destruct (Grade.grade [] y).
Qed.

Lemma let_body n i ty v b flag :
  limit n (ELet i ty v b flag)=S (limit n (instantiate b v)).
Proof.
  pose proof (@Grade.contract i ty v b flag) as step.
  destruct n;[exact step|]. cbn [limit]. unfold prefix.
  rewrite step. cbn [Sweep.reduce bare count]. now destruct (Batch.next _).
Qed.

Lemma meta n y : limit n (EMData y)=Grade.delay (limit n y).
Proof.
  destruct n;[reflexivity|]. cbn [limit]. rewrite tag. cbn [bare count].
  now destruct (Batch.next _).
Qed.

Lemma app n f a : limit (S n) (EApp f a)=
  match Batch.next (EApp f a) with Some z=>S (limit n z) | None=>0 end.
Proof. reflexivity. Qed.

Lemma budget y : Grade.grade [] y<=count (prefix y).
Proof.
  remember (Grade.grade [] y) as k eqn:val. unfold prefix. rewrite <-val.
  induction k as [|k ih] in y,val|-*;[lia|].
  destruct y;try discriminate.
  - destruct n;discriminate.
  - rewrite Grade.contract in val. injection val as eq.
    apply le_n_S. exact (ih _ eq).
  - cbn [Grade.grade] in val. destruct (Grade.grade [] y) eqn:eq;[discriminate|].
    apply le_n_S. apply ih. rewrite eq. now injection val.
Qed.

Lemma more n y : limit n y<=limit (S n) y.
Proof.
  induction n as [|n ih] in y|-*.
  - cbn [limit]. destruct (Batch.next (bare (prefix y)));[|reflexivity].
    pose proof (budget y). lia.
  - cbn [limit]. destruct (Batch.next (bare (prefix y))) as [z|];[|reflexivity].
    specialize (ih z). apply le_n_S. apply Nat.add_le_mono_l. exact ih.
Qed.

Theorem monotone n m y : n<=m -> limit n y<=limit m y.
Proof.
  induction 1;[reflexivity|]. eapply Nat.le_trans;[eassumption|apply more].
Qed.

(** Reference interpreter with two counters. An application costs one
    batch only when Batch.next can contract it. The ordinary depth
    counter decreases at every transition. *)
Fixpoint meter n k y :=
  match k with
  | 0=>y
  | S d=>match y with
    | EMData a=>EMData (meter n d a)
    | ELet _ _ v b _=>EMData (meter n d (instantiate b v))
    | EApp f a=>match n,Batch.next (EApp f a) with
      | S m,Some z=>EMData (meter m d z)
      | _,_=>y end
    | _=>y end
  end.

Lemma cut_meta k r y :
  Batch.reduce (Nat.min (S k) (Grade.delay r)) (EMData y)=
    EMData (Batch.reduce (Nat.min k r) y).
Proof. destruct r;[rewrite !Nat.min_0_r|];reflexivity. Qed.

Theorem exact n k y :
  meter n k y=Batch.reduce (Nat.min k (limit n y)) y.
Proof.
  induction k as [|k ih] in y,n|-*;[reflexivity|].
  destruct y;try (destruct n;reflexivity).
  - destruct n0,n;reflexivity.
  - destruct n as [|n];[reflexivity|]. rewrite app. cbn [meter].
    destruct (Batch.next (EApp y1 y2)) eqn:step;[|reflexivity].
    cbn [Nat.min Batch.reduce]. rewrite step. f_equal. apply ih.
  - rewrite let_body. cbn [meter Nat.min Batch.reduce Batch.next]. f_equal. apply ih.
  - rewrite meta,cut_meta. cbn [meter]. f_equal. apply ih.
Qed.

Lemma no_beta k y : meter 0 k y=Sweep.reduce k y.
Proof.
  induction k as [|k ih] in y|-*;[reflexivity|].
  destruct y;try reflexivity;cbn [meter Sweep.reduce];f_equal;apply ih.
Qed.

Theorem zero y k : Grade.grade [] y<=k ->
  Batch.reduce (limit 0 y) y=Sweep.reduce k y.
Proof.
  intro le. rewrite <-no_beta,exact. now rewrite Nat.min_r.
Qed.

Lemma no_cap n k y : k<=n -> meter n k y=Batch.reduce k y.
Proof.
  induction k as [|k ih] in y,n|-*;[reflexivity|].
  destruct n as [|n];intro le;[lia|].
  destruct y;try reflexivity.
  - cbn [meter Batch.reduce]. destruct (Batch.next _);[|reflexivity].
    f_equal. apply ih. lia.
  - cbn [meter Batch.reduce Batch.next]. f_equal. apply ih. lia.
  - cbn [meter Batch.reduce Batch.next]. f_equal. apply ih. lia.
Qed.

(** At n batches the answer is also reachable by an ordinary
    sweep of depth at least n, including when limit n y < n. *)
Theorem cofinal k y : exists d,k<=d /\ Batch.reduce d y=Batch.reduce (limit k y) y.
Proof.
  destruct (le_dec k (limit k y)) as [le|lt].
  - now exists (limit k y).
  - exists k. split;[reflexivity|].
    rewrite <-(@no_cap k k y (Nat.le_refl _)),exact,Nat.min_r by lia. reflexivity.
Qed.

Definition done n y:=Batch.reduce (limit n y) y.

Lemma attained n k y : limit n y<=k -> meter n k y=done n y.
Proof. unfold done. intro le. now rewrite exact,Nat.min_r. Qed.

Lemma done_meta n y : done n (EMData y)=EMData (done n y).
Proof. unfold done. rewrite meta. destruct (limit n y);reflexivity. Qed.

Lemma done_let n i ty v b flag :
  done n (ELet i ty v b flag)=EMData (done n (instantiate b v)).
Proof. unfold done. rewrite let_body. reflexivity. Qed.

Lemma done_app n f a z : Batch.next (EApp f a)=Some z ->
  done (S n) (EApp f a)=EMData (done n z).
Proof.
  intro hit. unfold done. rewrite app,hit. cbn [Batch.reduce]. now rewrite hit.
Qed.

Lemma original n y : done n y=y -> limit n y=0.
Proof.
  induction y;try (destruct n;reflexivity).
  - destruct n0,n;reflexivity.
  - destruct n as [|n];[reflexivity|].
    destruct (Batch.next (EApp y1 y2)) as [z|] eqn:step.
    + rewrite (@done_app _ _ _ _ step). discriminate.
    + now rewrite app,step.
  - rewrite done_let. discriminate.
  - rewrite done_meta,meta. injection 1 as same. now rewrite (IHy same).
Qed.

Theorem least n k y :
  meter n k y=Batch.reduce (limit n y) y <-> limit n y<=k.
Proof.
  split;[|apply attained]. fold (done n y).
  induction k as [|k ih] in y,n|-*.
  - intro eq. symmetry in eq. rewrite (@original n y eq). reflexivity.
  - destruct y;try (destruct n;intro;apply Nat.le_0_l).
    + destruct n0,n;intro;apply Nat.le_0_l.
    + destruct n as [|n];[intro;apply Nat.le_0_l|].
      rewrite app. cbn [meter]. destruct (Batch.next (EApp y1 y2)) as [z|] eqn:step.
      * rewrite (@done_app _ _ _ _ step). injection 1 as same. apply le_n_S. now apply ih.
      * intro. lia.
    + rewrite let_body,done_let. cbn [meter]. injection 1 as same. apply le_n_S. now apply ih.
    + rewrite meta,done_meta. cbn [meter]. injection 1 as same.
      apply ih in same. destruct (limit n y);cbn [Grade.delay];lia.
Qed.

Theorem stable n k y :
  (forall m,k<=m -> meter n m y=meter n k y) <-> limit n y<=k.
Proof.
  split.
  - intro eq. apply least. rewrite <-(eq (k+limit n y)) by lia. apply attained. lia.
  - intros enough m le. rewrite !attained by lia. reflexivity.
Qed.

Example missed n : limit n Batch.risky=0 /\ done n Batch.risky=Batch.risky.
Proof. destruct n;now split. Qed.

Theorem omega n : limit n Batch.omega=n.
Proof. induction n;[reflexivity|]. change (S (limit n Batch.omega)=S n). now rewrite IHn. Qed.

Corollary strict n : done (S n) Batch.omega<>done n Batch.omega.
Proof. unfold done. rewrite !omega. apply Batch.no_bound. Qed.

Print Assumptions tag.
Print Assumptions let_body.
Print Assumptions meta.
Print Assumptions app.
Print Assumptions budget.
Print Assumptions more.
Print Assumptions monotone.
Print Assumptions cut_meta.
Print Assumptions exact.
Print Assumptions no_beta.
Print Assumptions zero.
Print Assumptions no_cap.
Print Assumptions cofinal.
Print Assumptions attained.
Print Assumptions done_meta.
Print Assumptions done_let.
Print Assumptions done_app.
Print Assumptions original.
Print Assumptions least.
Print Assumptions stable.
Print Assumptions missed.
Print Assumptions omega.
Print Assumptions strict.
