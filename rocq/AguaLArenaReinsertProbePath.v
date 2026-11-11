(** A successful real wrapped probe traverses exactly a finite run of live
    unmarked slots distinct from the source, and stops at source/free/marked. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaSlots AguaLArenaGrowUpModel
  AguaLArenaGrowthValues AguaLArenaReinsertProbeModel.
Import X64Words AguaL AguaLArenaSlots AguaLArenaGrowUpModel AguaLArenaGrowthValues AguaLArenaReinsertProbeModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaReinsertProbePath.
Lemma walk_next n j k : walk n (probeNext n j) k=walk n j (Datatypes.S k).
Proof. induction k as [|k IH]; [reflexivity|cbn [walk]; rewrite IH; reflexivity]. Qed.
Lemma reinsert_continue_live m a ob i bt j : reinsertContinue m a ob i bt j=true ->
  j<>i /\ LiveU bt (upRead m a ob j).
Proof.
  unfold reinsertContinue; rewrite !andb_true_iff,negb_true_iff,eqb_false,!Z.ltb_lt; exact (fun H=>H).
Qed.
Lemma reinsert_stop m a ob i bt j : reinsertContinue m a ob i bt j=false ->
  j=i \/ ~LiveU bt (upRead m a ob j).
Proof.
  unfold reinsertContinue; destruct (eqb j i) eqn:Equal; cbn [negb andb];
    [intro; left; apply eqb_spec; exact Equal|].
  intro Stop; right; intros [Live Small].
  rewrite (proj2 (Z.ltb_lt _ _) Live),(proj2 (Z.ltb_lt _ _) Small) in Stop; discriminate.
Qed.
Theorem reinsert_probe_fuel_path fuel m a ob n i bt j d result : U j<U n ->
  reinsertProbeFuel fuel m a ob n i bt j d=Some result ->
  exists distance,result=walk n j distance /\
    (forall e,(e<distance)%nat -> walk n j e<>i /\ LiveU bt (upRead m a ob (walk n j e))) /\
    (result=i \/ ~LiveU bt (upRead m a ob result)).
Proof.
  revert j d result; induction fuel as [|fuel IH]; intros j d result Inside Run;
    cbn [reinsertProbeFuel] in Run.
  - destruct (reinsertContinue m a ob i bt j) eqn:Continue; [discriminate|].
    inversion Run; subst result; exists 0%nat; split; [reflexivity|]; split; [intros; lia|apply reinsert_stop; exact Continue].
  - destruct (reinsertContinue m a ob i bt j) eqn:Continue.
    + destruct (U d<?U n) eqn:Budget; [|discriminate].
      destruct (IH (probeNext n j) (add d (W 1)) result (probe_next_bounded n j Inside) Run)
        as [distance [At [Path Stop]]].
      exists (Datatypes.S distance); split; [rewrite <-walk_next; exact At|]; split; [|exact Stop].
      intros [|e] Before.
      * exact (reinsert_continue_live m a ob i bt j Continue).
      * rewrite <-walk_next; apply Path; lia.
    + inversion Run; subst result; exists 0%nat; split; [reflexivity|]; split; [intros; lia|apply reinsert_stop; exact Continue].
Qed.
Theorem reinsert_probe_path m a ob n i bt j d result : U j<U n ->
  reinsertProbe m a ob n i bt j d=Some result ->
  U result<U n /\ exists distance,result=walk n j distance /\
    (forall e,(e<distance)%nat -> walk n j e<>i /\ LiveU bt (upRead m a ob (walk n j e))) /\
    (result=i \/ ~LiveU bt (upRead m a ob result)).
Proof.
  intros Inside Run; destruct (reinsert_probe_fuel_path (Z.to_nat (U n-U d)) m a ob n i bt j d result Inside Run)
    as [distance [At [Path Stop]]]; split.
  - rewrite At; apply walk_bounded; exact Inside.
  - exists distance; exact (conj At (conj Path Stop)).
Qed.
Print Assumptions reinsert_probe_path.
End AguaLArenaReinsertProbePath.
