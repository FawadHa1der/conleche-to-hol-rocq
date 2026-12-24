(** A pair preserving every numerical barrier, including barriers
    above a zero start. These need not be recoverable from the orbit
    that begins at zero. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax SemanticModel.
From Joint Require Import Eventual FibreLevel JoinLevel MultiDecl MultiSpectrum MultiPair.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition invariant (rs:list entry) (b:nat) :=
  vlevel_eval [b] (peak rs) <= b.

Lemma positive_invariant rs b : valid rs -> 0 < b ->
  (invariant rs b <-> ~ JoinLevel.rises (peak rs) /\ vlevel_eval [1] (peak rs) <= b).
Proof.
  intros ok pos. unfold invariant, JoinLevel.rises.
  rewrite (positive_formula (peak_wf ok) pos).
  pose proof (positive_formula (peak_wf ok) (le_n 1)) as at_one.
  destruct (classify (peak rs)) as [c|[|k]].
  - split; [intro h; split; [intros [? e]; discriminate|lia]|intros; lia].
  - split; [intro h; split; [intros [? e]; discriminate|lia]|intros; lia].
  - split; [intros; lia|intros [no _]; exfalso; apply no; now exists k].
Qed.

Lemma retain_two rs v w : valid rs -> In v (levels rs) -> In w (levels rs) ->
  exists ss, incl ss rs /\ length ss <= 2 /\ valid ss /\
    In v (levels ss) /\ In w (levels ss).
Proof.
  intros ok a b. apply in_map_iff in a,b.
  destruct a as [[x u] [<- hx]], b as [[y t] [<- hy]]. cbn [snd].
  destruct (name_eqb x y) eqn:keys.
  - apply name_eqb_eq in keys. subst y.
    pose proof (@member_unique name rs (named_distinct ok) x u t hx hy) as e. subst t.
    assert (sub : incl [(x,u)] rs) by (intros i [<-|[]]; exact hx).
    exists [(x,u)]. split; [exact sub|]. split; [cbn; lia|].
    split; [apply (restrict_valid ok sub); constructor; [tauto|constructor]|].
    split; now left.
  - assert (sub : incl [(x,u);(y,t)] rs) by (intros i [<-|[<-|[]]]; assumption).
    exists [(x,u);(y,t)]. split; [exact sub|]. split; [cbn; lia|].
    split; [|split; [now left|right; now left]].
    apply (restrict_valid ok sub). constructor; [|constructor; [tauto|constructor]].
    cbn [map fst In]. intros [e|[]]. subst y.
    rewrite name_eqb_refl in keys. discriminate.
Qed.

Lemma rises_dec v : {JoinLevel.rises v}+{~ JoinLevel.rises v}.
Proof.
  unfold JoinLevel.rises. destruct (classify v) as [c|[|k]];
    [right|right|left;now exists k]; intros [? e]; discriminate.
Defined.

(** If some transfer has a positive offset, no positive barrier
    survives it. Otherwise it suffices to maximize the value at one. *)
Lemma positive_witness rs : valid rs -> levels rs <> [] ->
  exists v, In v (levels rs) /\
    forall ss, incl ss rs -> valid ss -> In v (levels ss) ->
    forall b, 0 < b -> (invariant ss b <-> invariant rs b).
Proof.
  intros ok ne. destruct (rises_dec (peak rs)) as [h|stop].
  - destruct (proj1 (combined_rises _) h) as [v [a p]].
    exists v. split; [exact a|]. intros ss _ good retained b pos.
    assert (active : JoinLevel.rises (peak ss))
      by (apply combined_rises; now exists v).
    rewrite (positive_invariant good pos), (positive_invariant ok pos). tauto.
  - destruct (attained_nonempty 1 ne) as [v [a p]].
    exists v. split; [exact a|]. intros ss sub good retained b pos.
    assert (less : incl (levels ss) (levels rs)) by exact (incl_map snd sub).
    assert (bounded : ~ JoinLevel.rises (peak ss)).
    { intro h. apply stop. destruct (proj1 (combined_rises _) h) as [u [m r]].
      apply combined_rises. exists u. exact (conj (less _ m) r). }
    rewrite (positive_invariant good pos), (positive_invariant ok pos).
    unfold peak in *. rewrite (match_member less retained p). tauto.
Qed.

Theorem invariant_pair rs : valid rs -> exists ss,
  incl ss rs /\ length ss <= 2 /\ valid ss /\
  forall b, invariant ss b <-> invariant rs b.
Proof.
  intro ok. destruct rs as [|r rs].
  - exists []. split; [apply incl_refl|]. split; [apply Nat.le_0_l|].
    split; [exact ok|reflexivity].
  - assert (ne : levels (r::rs) <> []) by discriminate.
    destruct (attained_nonempty 0 ne) as [v [m eq]].
    destruct (positive_witness ok ne) as [w [p h]].
    destruct (retain_two ok m p) as (ss & sub & len & good & a & d).
    exists ss. split; [exact sub|]. split; [exact len|]. split; [exact good|].
    intros [|b].
    + unfold invariant, peak.
      assert (less : incl (levels ss) (levels (r::rs))) by exact (incl_map snd sub).
      now rewrite (match_member less a eq).
    + exact (h ss sub good d _ (Nat.lt_0_succ b)).
Qed.

Print Assumptions positive_invariant.
Print Assumptions retain_two.
Print Assumptions rises_dec.
Print Assumptions positive_witness.
Print Assumptions invariant_pair.

(** A canonical, directly comparable record of the invariants. At a
    positive input S b the relevant lower bound on b is the predecessor
    of the value at one. This identifies zero and one on that side. *)
Definition positive_floor rs :=
  if rises_dec (peak rs) then None else Some (Nat.pred (vlevel_eval [1] (peak rs))).

Definition profile rs := (Nat.eqb (vlevel_eval [0] (peak rs)) 0, positive_floor rs).

Definition above (p:option nat) b :=
  match p with None => False | Some k => k <= b end.

Lemma read_profile rs : valid rs -> forall b, invariant rs b <->
  match b with
  | 0 => fst (profile rs) = true
  | S i => above (snd (profile rs)) i
  end.
Proof.
  intros ok [|b]; unfold profile; cbn [fst snd].
  - unfold invariant. rewrite Nat.eqb_eq. lia.
  - rewrite (positive_invariant ok (Nat.lt_0_succ b)).
    unfold positive_floor. destruct (rises_dec (peak rs)); cbn [above]; [tauto|]. split; [intros [_ h]; lia|intro h; split; [assumption|lia]].
Qed.

Lemma above_unique p q : (forall b, above p b <-> above q b) -> p = q.
Proof.
  destruct p as [x|], q as [y|]; cbn [above]; intro h.
  - pose proof (h x). pose proof (h y). f_equal. lia.
  - exfalso. exact (proj1 (h x) (le_n x)).
  - exfalso. exact (proj2 (h y) (le_n y)).
  - reflexivity.
Qed.

Theorem profile_exact rs ss : valid rs -> valid ss ->
  (profile rs = profile ss <-> forall b, invariant rs b <-> invariant ss b).
Proof.
  intros r s. split.
  - intros e b. rewrite (read_profile r), (read_profile s), e. reflexivity.
  - intro h. pose proof (h 0) as z. rewrite (read_profile r), (read_profile s) in z.
    assert (p : snd (profile rs) = snd (profile ss)).
    { apply above_unique. intro b. rewrite <- (read_profile r (S b)), <- (read_profile s (S b)).
      exact (h (S b)). }
    destruct (profile rs) as [[|] i], (profile ss) as [[|] j]; cbn in *; intuition congruence.
Qed.

Print Assumptions read_profile.
Print Assumptions above_unique.
Print Assumptions profile_exact.

Theorem invariants_dec rs ss : valid rs -> valid ss ->
  {forall b, invariant rs b <-> invariant ss b} +
  {~ forall b, invariant rs b <-> invariant ss b}.
Proof.
  intros r s. assert (dec : {profile rs = profile ss} + {profile rs <> profile ss})
    by (repeat decide equality).
  destruct dec as [e|ne].
  - left. exact (proj1 (profile_exact r s) e).
  - right. intro h. exact (ne (proj2 (profile_exact r s) h)).
Defined.

Print Assumptions invariants_dec.
