(** The maximum over arbitrary backward call graphs is attained by
    taking powers of the immediately preceding function. The upper
    bound holds even on malformed indices interpreted as zero scores. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import WhnfPolicy.
From Joint Require Import ComposeData ComposeOpt.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Lemma dominant ds w : exists i,pay ds w<=length w*nth i ds 0.
Proof.
  induction w as [|x w [i ih]];[exists 0;reflexivity|].
  cbn [pay length Nat.mul]. destruct (le_dec (nth x ds 0) (nth i ds 0)) as [le|gt].
  - exists i. lia.
  - exists x. apply Nat.add_le_mono;[lia|].
    eapply Nat.le_trans;[exact ih|]. apply Nat.mul_le_mono_l. lia.
Qed.

Lemma appended (ds:list nat) x i :
  nth i (ds++[x]) 0=nth i ds 0 \/ nth i (ds++[x]) 0=x.
Proof.
  induction ds as [|a ds ih] in i|-*;destruct i;try (left;reflexivity);try (right;reflexivity).
  - destruct i;left;reflexivity.
  - exact (ih i).
Qed.

Lemma last_score (ds:list nat) x : nth (length ds) (ds++[x]) 0=x.
Proof. induction ds;[reflexivity|assumption]. Qed.

Lemma scaled gs : forall n d i,size gs+d<=n -> d*nth i (scores gs) 0<=peak n.
Proof.
  induction gs as [|w gs ih];intros n d i room.
  - destruct i;rewrite Nat.mul_0_r;apply Nat.le_0_l.
  - cbn [scores size] in *.
    destruct (appended (scores gs) (S (pay (scores gs) w)) i) as [old|new].
    + rewrite old. apply ih. lia.
    + rewrite new.
      destruct (dominant (scores gs) w) as [j cost].
      apply Nat.le_trans with (d*S (peak (size gs+length w))).
      * apply Nat.mul_le_mono_l,le_n_S.
        exact (Nat.le_trans _ _ _ cost (ih _ (length w) j (Nat.le_refl _))).
      * apply upper. lia.
Qed.

Theorem bounded gs w n : size gs+length w<=n -> pay (scores gs) w<=peak n.
Proof.
  intro room. destruct (dominant (scores gs) w) as [i cost].
  exact (Nat.le_trans _ _ _ cost (@scaled gs n _ i room)).
Qed.

Theorem small gs w : size gs+length w<=40 -> pay (scores gs) w<normal_whnf_rounds.
Proof. intro room. exact (Nat.le_lt_trans _ _ _ (@bounded gs w 40 room) forty). Qed.

Lemma copies ds i d : pay ds (repeat i d)=d*nth i ds 0.
Proof. induction d;[reflexivity|cbn [pay repeat Nat.mul];now rewrite IHd]. Qed.

Definition power (gs:graph) (w:word) := w=repeat (length gs-1) (length w).
Fixpoint powers (gs:graph) :=
  match gs with []=>True | w::xs=>power xs w /\ powers xs end.

Theorem optimal n : exists gs w,
  valid gs /\ below (length gs) w /\ powers gs /\ power gs w /\
  size gs+length w=n /\ pay (scores gs) w=peak n.
Proof.
  induction n as [n ih] using lt_wf_ind. destruct n as [|n].
  - exists [],[]. repeat split;try constructor.
  - destruct (witness n) as (k & d & budget & price).
    destruct (ih k ltac:(lia)) as (gs & w & ok & vis & ps & p & cost & eq).
    exists (w::gs),(repeat (length gs) d).
    split;[exact (conj vis ok)|]. split.
    + unfold below. rewrite Forall_forall. intros i inlist. apply repeat_spec in inlist.
      cbn [length]. lia.
    + split;[exact (conj p ps)|]. split.
      * unfold power. rewrite repeat_length. replace (length (w::gs)-1) with (length gs) by (cbn [length];lia). reflexivity.
      * split;[cbn [size];rewrite repeat_length;lia|].
        rewrite copies,price. cbn [scores]. rewrite <-scores_length,last_score,eq. reflexivity.
Qed.

Theorem switch : exists gs w,
  valid gs /\ below (length gs) w /\ powers gs /\ power gs w /\ size gs+length w=41 /\
  normal_whnf_rounds<=pay (scores gs) w /\ pay (scores gs) w<eager_whnf_rounds.
Proof.
  destruct (optimal 41) as (gs & w & ok & vis & ps & p & cost & eq).
  exists gs,w. rewrite eq. exact (conj ok (conj vis (conj ps (conj p (conj cost crossing))))).
Qed.

Print Assumptions dominant.
Print Assumptions appended.
Print Assumptions last_score.
Print Assumptions scaled.
Print Assumptions bounded.
Print Assumptions small.
Print Assumptions copies.
Print Assumptions optimal.
Print Assumptions switch.
