(** Finite combinations of one-parameter motive levels. The pointwise
    maximum is attained by an actual input unless the list is empty.
    There is no requirement to construct a new recursor for the max. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import SemanticModel.
From Joint Require Import Eventual FibreLevel.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Fixpoint combined (vs:list VLevel) :=
  match vs with [] => VLZero | v::xs => VLMax v (combined xs) end.

Lemma combined_wf vs : Forall (vlevel_wf 1) vs -> vlevel_wf 1 (combined vs).
Proof. induction 1; [exact I|now split]. Qed.

Lemma member_le vs v n : In v vs -> vlevel_eval [n] v <= vlevel_eval [n] (combined vs).
Proof.
  induction vs as [|a vs ih]; cbn [In combined vlevel_eval]; [contradiction|].
  intros [->|h]; [apply Nat.le_max_l|specialize (ih h); lia].
Qed.

Lemma attained_nonempty vs n : vs <> [] -> exists v,
  In v vs /\ vlevel_eval [n] (combined vs) = vlevel_eval [n] v.
Proof.
  induction vs as [|a vs ih]; [contradiction|].
  intros _. cbn [In combined vlevel_eval].
  destruct (le_dec (vlevel_eval [n] (combined vs)) (vlevel_eval [n] a)) as [le|gt].
  - exists a. split; [now left|lia].
  - assert (ne : vs <> []) by (intros ->; apply gt; apply Nat.le_0_l).
    destruct (ih ne) as [v [m e]]. exists v. split; [now right|lia].
Qed.

Lemma attained vs n : vlevel_eval [n] (combined vs) = 0 \/
  exists v, In v vs /\ vlevel_eval [n] (combined vs) = vlevel_eval [n] v.
Proof.
  destruct vs; [now left|right; apply attained_nonempty; discriminate].
Qed.

Definition starts v := 0 < vlevel_eval [0] v.
Definition rises v := exists k, classify v = growing (S k).

Lemma combined_starts vs :
  starts (combined vs) <-> exists v, In v vs /\ starts v.
Proof.
  unfold starts. split.
  - intro pos. destruct (attained vs 0) as [e|[v [h e]]]; [lia|].
    exists v. split; [assumption|lia].
  - intros [v [h start]]. exact (Nat.lt_le_trans _ _ _ start (member_le 0 h)).
Qed.

Lemma either_rises v w : rises (VLMax v w) <-> rises v \/ rises w.
Proof.
  unfold rises. cbn [classify].
  destruct (classify v) as [a|[|a]], (classify w) as [b|[|b]];
    cbn [join Nat.max]; split;
    first [intros _; left; eexists; reflexivity
          |intros _; right; eexists; reflexivity
          |intros _; eexists; reflexivity
          |intros [k h]; discriminate
          |intros [[k h]|[k h]]; discriminate].
Qed.

Lemma combined_rises vs :
  rises (combined vs) <-> exists v, In v vs /\ rises v.
Proof.
  induction vs as [|a vs ih].
  - split; [intros [k h]; discriminate|intros [v [[] _]]].
  - cbn [combined]. rewrite either_rises, ih. split.
    + intros [h|[v [m h]]]; [exists a|exists v]; cbn; tauto.
    + intros [v [[->|m] h]]; [now left|right; now exists v].
Qed.

Theorem combined_advances vs :
  advances (combined vs) <->
    (exists v, In v vs /\ starts v) /\ (exists w, In w vs /\ rises w).
Proof. rewrite <- combined_starts, <- combined_rises. reflexivity. Qed.

Theorem advancing_pair vs :
  advances (combined vs) <-> exists v w,
    In v vs /\ In w vs /\ advances (combined [v;w]).
Proof.
  rewrite combined_advances. split.
  - intros [[v [a h]] [w [b j]]]. exists v,w. split; [exact a|]. split; [exact b|].
    apply combined_advances. split; [exists v|exists w]; cbn [In]; tauto.
  - intros [v [w [a [b adv]]]].
    destruct (proj1 (combined_advances _) adv) as [[i [[<-|[<-|[]]] p]] [j [[<-|[<-|[]]] q]]];
      split; eauto.
Qed.

Print Assumptions combined_wf.
Print Assumptions member_le.
Print Assumptions attained_nonempty.
Print Assumptions attained.
Print Assumptions combined_starts.
Print Assumptions either_rises.
Print Assumptions combined_rises.
Print Assumptions combined_advances.
Print Assumptions advancing_pair.

(** A single pair of original members witnesses the entire spectrum.
    In the bounded case take one maximizing the first iterate, then
    one maximizing the second at exactly that first input. *)
Lemma advances_incl xs vs : incl xs vs -> advances (combined xs) -> advances (combined vs).
Proof.
  intros sub h. destruct (proj1 (combined_advances _) h) as [[i [a p]] [j [b q]]].
  apply combined_advances. split.
  - exists i. exact (conj (sub _ a) p).
  - exists j. exact (conj (sub _ b) q).
Qed.

Lemma match_member xs vs v n : incl xs vs -> In v xs ->
  vlevel_eval [n] (combined vs) = vlevel_eval [n] v ->
  vlevel_eval [n] (combined xs) = vlevel_eval [n] (combined vs).
Proof.
  intros sub a e. pose proof (member_le n a).
  destruct (attained xs n) as [z|[u [b r]]]; [lia|].
  pose proof (member_le n (sub _ b)). lia.
Qed.

Theorem orbit_pair vs : vs <> [] -> exists v w, In v vs /\ In w vs /\
  orbit (combined [v;w]) 1 = orbit (combined vs) 1 /\
  orbit (combined [v;w]) 2 = orbit (combined vs) 2.
Proof.
  intro ne. destruct (attained_nonempty 0 ne) as [v [a p]].
  destruct (attained_nonempty (vlevel_eval [0] (combined vs)) ne) as [w [b q]].
  assert (sub : incl [v;w] vs) by (intros x [<-|[<-|[]]]; assumption).
  exists v,w. split; [exact a|]. split; [exact b|].
  pose proof (match_member sub (or_introl eq_refl) p) as e.
  split; [exact e|]. cbn [orbit]. rewrite e. exact (match_member sub (or_intror (or_introl eq_refl)) q).
Qed.

Theorem spectrum_pair vs : vs <> [] -> exists v w, In v vs /\ In w vs /\
  forall k, reaches (combined [v;w]) k = reaches (combined vs) k.
Proof.
  intro ne. destruct (advances_dec (combined vs)) as [adv|stop].
  - destruct (proj1 (advancing_pair vs) adv) as [v [w [a [b h]]]].
    exists v,w. split; [exact a|]. split; [exact b|]. intro k.
    unfold reaches. destruct (advances_dec (combined vs)),
      (advances_dec (combined [v;w])); tauto.
  - destruct (orbit_pair ne) as [v [w [a [b [_ second]]]]].
    exists v,w. split; [exact a|]. split; [exact b|]. intro k.
    unfold reaches. destruct (advances_dec (combined vs)); [contradiction|].
    destruct (advances_dec (combined [v;w])) as [bad|]; [|now rewrite second].
    exfalso. apply stop. eapply advances_incl; [|exact bad].
    intros x [<-|[<-|[]]]; assumption.
Qed.

Print Assumptions advances_incl.
Print Assumptions match_member.
Print Assumptions orbit_pair.
Print Assumptions spectrum_pair.

(** Exact evaluation on every list of universe arguments is a stricter
    requirement. The values at zero, one and one past the positive
    floor determine the whole unary function. *)
Lemma three_values v w : vlevel_wf 1 v -> vlevel_wf 1 w ->
  vlevel_eval [0] v = vlevel_eval [0] w ->
  vlevel_eval [1] v = vlevel_eval [1] w ->
  vlevel_eval [S (vlevel_eval [1] w)] v = vlevel_eval [S (vlevel_eval [1] w)] w ->
  vlevel_equiv v w.
Proof.
  intros hv hw z p large ls. rewrite (first_entry hv ls), (first_entry hw ls).
  destruct (hd 0 ls) as [|n]; [exact z|].
  pose proof (positive_formula hv (le_n 1)) as a.
  pose proof (positive_formula hw (le_n 1)) as b.
  pose proof (Nat.lt_0_succ (vlevel_eval [1] w)) as pos.
  rewrite (positive_formula hv pos), (positive_formula hw pos) in large.
  rewrite (positive_formula hv (Nat.lt_0_succ n)), (positive_formula hw (Nat.lt_0_succ n)).
  destruct (classify v), (classify w); lia.
Qed.

Theorem equivalent_triple vs : Forall (vlevel_wf 1) vs -> vs <> [] ->
  exists x y z, In x vs /\ In y vs /\ In z vs /\
    vlevel_equiv (combined [x;y;z]) (combined vs).
Proof.
  intros hv ne.
  destruct (attained_nonempty 0 ne) as [x [a h]].
  destruct (attained_nonempty 1 ne) as [y [b j]].
  destruct (attained_nonempty (S (vlevel_eval [1] (combined vs))) ne) as [z [c g]].
  assert (sub : incl [x;y;z] vs) by (intros u [<-|[<-|[<-|[]]]]; assumption).
  exists x,y,z. split; [exact a|]. split; [exact b|]. split; [exact c|].
  apply three_values.
  - apply combined_wf. apply Forall_forall. intros u m. exact (proj1 (Forall_forall _ _) hv u (sub _ m)).
  - exact (combined_wf hv).
  - exact (match_member sub (or_introl eq_refl) h).
  - exact (match_member sub (or_intror (or_introl eq_refl)) j).
  - exact (match_member sub (or_intror (or_intror (or_introl eq_refl))) g).
Qed.

Definition one := VLSucc VLZero.
Definition delayed := VLIMax (VLSucc (VLParam 0)) (VLParam 0).
Definition floor4 := VLIMax (VLSucc (VLSucc (VLSucc one))) (VLParam 0).
Definition triple := [one;floor4;delayed].

Lemma joint_growth :
  Forall (vlevel_wf 1) [one;delayed] /\
  ~ advances one /\ ~ advances delayed /\ advances (combined [one;delayed]) /\
  (forall k, reaches one k = true <-> k <= 1) /\
  (forall k, reaches delayed k = true <-> k = 0).
Proof.
  split; [repeat constructor|].
  split; [intros [_ [k h]]; discriminate|].
  split; [intros [h _]; inversion h|].
  split; [split; [exact (le_n 1)|now exists 0]|].
  split; intro k.
  - change (Nat.leb k 1 = true <-> k <= 1). apply Nat.leb_le.
  - change (Nat.leb k 0 = true <-> k = 0). rewrite Nat.leb_le. lia.
Qed.

Lemma joint_plateau :
  Forall (vlevel_wf 1) [one;floor4] /\
  (forall k, reaches floor4 k = true <-> k = 0) /\
  (forall k, reaches (combined [one;floor4]) k = true <-> k <= 4).
Proof.
  split; [repeat constructor|].
  split; intro k.
  - change (Nat.leb k 0 = true <-> k = 0). rewrite Nat.leb_le. lia.
  - change (Nat.leb k 4 = true <-> k <= 4). apply Nat.leb_le.
Qed.

(** A pair can preserve the whole spectrum, but no pair preserves
    the first three iterates of [triple]. *)
Theorem triple_sharp :
  Forall (vlevel_wf 1) triple /\
  orbit (combined triple) 1 = 1 /\ orbit (combined triple) 2 = 4 /\
  orbit (combined triple) 3 = 5 /\
  forall x y, In x triple -> In y triple ->
    exists n, n <= 3 /\ orbit (combined [x;y]) n <> orbit (combined triple) n.
Proof.
  split; [repeat constructor|]. do 3 (split; [reflexivity|]).
  intros x y [<-|[<-|[<-|[]]]] [<-|[<-|[<-|[]]]];
    first [exists 1; split; [lia|discriminate]
          |exists 2; split; [lia|discriminate]
          |exists 3; split; [lia|discriminate]].
Qed.

Print Assumptions three_values.
Print Assumptions equivalent_triple.
Print Assumptions joint_growth.
Print Assumptions joint_plateau.
Print Assumptions triple_sharp.

(** The pair theorem can be applied to named declarations. Keep the
    actual declarations, maintain distinct keys and use just one
    member if the witness pair supplied the same level twice. *)
Lemma orbit_equiv v w : vlevel_equiv v w -> forall n, orbit v n = orbit w n.
Proof.
  intro h. induction n as [|n ih]; [reflexivity|].
  cbn [orbit]. rewrite ih. apply h.
Qed.

Lemma reaches_equiv v w : vlevel_equiv v w -> forall k, reaches v k = reaches w k.
Proof.
  intros h k. unfold reaches. rewrite (orbit_equiv h).
  assert (iff : advances v <-> advances w).
  { unfold advances. rewrite (h [0]), (classify_eq h). reflexivity. }
  destruct (advances_dec v), (advances_dec w); tauto.
Qed.

Lemma member_unique {K:Type} (xs:list (K*VLevel)) :
  NoDup (map fst xs) -> forall x u v, In (x,u) xs -> In (x,v) xs -> u = v.
Proof.
  induction xs as [|[y w] xs ih]; [contradiction|].
  intro nodup. inversion nodup as [|? ? fresh nd]; subst.
  intros x u v [l|l] [r|r].
  - congruence.
  - inversion l; subst. exfalso. apply fresh. exact (in_map fst _ _ r).
  - inversion r; subst. exfalso. apply fresh. exact (in_map fst _ _ l).
  - exact (ih nd x _ _ l r).
Qed.

Theorem named_pair {K:Type} (xs:list (K*VLevel)) : NoDup (map fst xs) ->
  exists ys, incl ys xs /\ NoDup (map fst ys) /\ length ys <= 2 /\
    (forall k, reaches (combined (map snd ys)) k = reaches (combined (map snd xs)) k).
Proof.
  intro nodup. destruct xs as [|a xs].
  - exists []. split; [apply incl_refl|]. split; [constructor|]. split; [apply Nat.le_0_l|reflexivity].
  - destruct (spectrum_pair (vs:=map snd (a::xs)) ltac:(discriminate))
      as [v [w [hv [hw p]]]].
    apply in_map_iff in hv, hw.
    destruct hv as [[x u] [<- hx]], hw as [[y t] [<- hy]]. cbn [snd] in p.
    assert (dec : {u=t}+{u<>t}) by (decide equality; apply Nat.eq_dec).
    destruct dec as [->|different].
    + exists [(x,t)]. split; [intros b [<-|[]]; exact hx|].
      split; [constructor; [tauto|constructor]|]. split; [cbn; lia|].
      intro k. rewrite <- (p k). apply reaches_equiv.
      intro ls. cbn [combined map snd vlevel_eval]. lia.
    + exists [(x,u);(y,t)]. split; [intros b [<-|[<-|[]]]; assumption|].
      split; [|split; [cbn; lia|exact p]].
      constructor; [|constructor; [tauto|constructor]].
      cbn [map fst In]. intros [e|[]]. subst y.
      exact (different (@member_unique K (a::xs) nodup x u t hx hy)).
Qed.

Print Assumptions orbit_equiv.
Print Assumptions reaches_equiv.
Print Assumptions member_unique.
Print Assumptions named_pair.
