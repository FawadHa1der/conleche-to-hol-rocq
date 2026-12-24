(** Exact optimization on the valuations where the input vanishes.
    All coordinates outside the forced set may share one free parameter.
    If the restricted output is bounded, it is constant on this whole set. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Unbounded Numerical StratClosed LimitDecl
  MultiDecl FlexDecl SharedDecl SharedTransfer SharedLevel SharedSearch SharedBounds
  SharedSpectrum OriginAxis OriginCollapse.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.

Fixpoint forced (u:VLevel) (i:nat) :=
  match u with
  | VLZero | VLSucc _ => false
  | VLParam j => i =? j
  | VLMax a b => forced a i || forced b i
  | VLIMax _ b => forced b i
  end.

Lemma zero u xs :
  val xs u = 0 <-> val [] u = 0 /\ forall i, forced u i = true -> nth i xs 0 = 0.
Proof.
  induction u as [|u ih|u ih v jh|u ih v jh|j];cbn [vlevel_eval forced].
  - intuition discriminate.
  - split; [discriminate|intros [bad _]; discriminate].
  - split.
    + intro h. destruct (proj1 ih ltac:(lia)) as [a b],(proj1 jh ltac:(lia)) as [c d].
      split;[lia|]. intros i m. apply orb_true_iff in m. destruct m;auto.
    + intros [h f].
      assert (a : val xs u = 0) by (apply ih;split;[lia|];intros i m;apply f,orb_true_iff;auto).
      assert (b : val xs v = 0) by (apply jh;split;[lia|];intros i m;apply f,orb_true_iff;auto).
      lia.
  - assert (z : forall x y, vlevel_imax_nat x y = 0 <-> y = 0).
    { unfold vlevel_imax_nat. intros x [|k];lia. }
    now rewrite !z.
  - split.
    + intro h. split;[destruct j;reflexivity|]. intros i m. now apply Nat.eqb_eq in m as ->.
    + intros [_ f]. exact (f j (Nat.eqb_refl j)).
Qed.

Definition parameters U u :=
  map (fun i => if forced u i then VLZero else VLParam 0) (seq 0 U).
Definition restrict_to U u v := vlevel_inst (parameters U u) v.
Definition values U u xs := map (val xs) (parameters U u).

Lemma scoped U u : Forall (vlevel_wf 1) (parameters U u).
Proof.
  apply Forall_forall. intros x m. apply in_map_iff in m as [i [<- _]].
  destruct (forced u i);[exact I|exact (le_n 1)].
Qed.

Lemma coordinate U u xs i : i < U ->
  nth i (values U u xs) 0 = if forced u i then 0 else nth 0 xs 0.
Proof.
  intro h. unfold values,parameters. rewrite map_map.
  set (f := fun i => val xs (if forced u i then VLZero else VLParam 0)).
  assert (b : i < length (map f (seq 0 U))) by now rewrite length_map,length_seq.
  rewrite (nth_indep _ _ (f 0) b),map_nth,seq_nth by assumption.
  unfold f. cbn [Nat.add]. destruct (forced u i); reflexivity.
Qed.

Lemma realizes U u xs : val [] u = 0 -> val (values U u xs) u = 0.
Proof.
  intro p. apply zero. split;[assumption|]. intros i m.
  destruct (Nat.lt_ge_cases i U).
  - now rewrite coordinate,m by assumption.
  - apply nth_overflow. unfold values,parameters. rewrite !length_map,length_seq. assumption.
Qed.

Lemma mono U v xs ys : vlevel_wf U v ->
  (forall i, i < U -> nth i xs 0 <= nth i ys 0) -> val xs v <= val ys v.
Proof.
  intros wf le. induction v as [|v ih|a ih b jh|a ih b jh|i];
    cbn [vlevel_wf vlevel_eval] in *.
  - lia.
  - specialize (ih wf);lia.
  - specialize (ih (proj1 wf)). specialize (jh (proj2 wf));lia.
  - specialize (ih (proj1 wf)). specialize (jh (proj2 wf)). unfold vlevel_imax_nat. destruct (val xs b),(val ys b);lia.
  - apply le,wf.
Qed.

Lemma covers U u v xs : vlevel_wf U v -> val xs u = 0 ->
  exists ys, val xs v <= val ys (restrict_to U u v).
Proof.
  intros wf h. apply zero in h as [_ h]. set (t := fold_right Nat.max 0 xs).
  assert (cap : forall i, nth i xs 0 <= t).
  { unfold t. clear. induction xs as [|a xs ih];intros [|i];cbn;try lia. specialize (ih i). lia. }
  exists [t]. unfold restrict_to. rewrite vlevel_inst_eval.
  apply (@mono U v xs (values U u [t]) wf). intros i b. rewrite coordinate by assumption.
  destruct (forced u i) eqn:f;[rewrite (h i f);lia|apply cap].
Qed.

Lemma at_origin U u v : vlevel_wf U v ->
  val [] (restrict_to U u v) = val [] v.
Proof.
  intro wf. unfold restrict_to. rewrite vlevel_inst_eval.
  apply (@same_eval U [] (values U u []));[|assumption].
  intros i h. rewrite coordinate by assumption. destruct (forced u i),i;reflexivity.
Qed.

Definition direct u v n := exists xs, val xs u = 0 /\ n <= val xs v.
Definition free U u v :=
  (val [] u =? 0) &&
    match ceiling (restrict_to U u v) with Some _ => false | None => true end.

Lemma unlimited U u v : vlevel_wf U v ->
  (free U u v = true <-> forall n, direct u v n).
Proof.
  intro wf. unfold free. rewrite andb_true_iff,Nat.eqb_eq.
  assert (eq : (match ceiling (restrict_to U u v) with Some _ => false | None => true end = true)
          <-> ceiling (restrict_to U u v) = None).
  { destruct (ceiling _);split;congruence. }
  rewrite eq,ceiling_none. split.
  - intros [z big] n. destruct (big n) as [ys hit].
    exists (values U u ys). split;[apply realizes,z|]. unfold restrict_to in hit. now rewrite vlevel_inst_eval in hit.
  - intro all. split.
    + destruct (all 0) as [xs [h _]]. now apply zero in h.
    + intro n. destruct (all n) as [xs [z h]].
      destruct (@covers U u v xs wf z) as [ys ge]. exists ys. lia.
Qed.

Lemma flat U u v : vlevel_wf U v -> free U u v = false ->
  forall xs, val xs u = 0 -> val xs v = val [] v.
Proof.
  intros wf f xs z. assert (org : val [] u = 0) by now apply zero in z.
  unfold free in f. rewrite org,Nat.eqb_refl in f.
  pose proof (ceiling_spec (restrict_to U u v)) as c.
  destruct (ceiling _) as [k|];[|discriminate].
  destruct (@covers U u v xs wf z) as [ys ge].
  pose proof (@mono U v [] xs wf ltac:(intros [|i] _;apply Nat.le_0_l)) as lo.
  pose proof (@at_origin U u v wf) as a. rewrite c in ge,a. lia.
Qed.

Theorem optimum U u v : vlevel_wf U v -> forall n,
  direct u v n <-> (val [] u = 0 /\ n <= val [] v) \/ free U u v = true.
Proof.
  intros wf n. split.
  - intros [xs [z h]]. destruct (free U u v) eqn:f;[now right|left].
    rewrite (@flat U u v wf f xs z) in h. apply zero in z. tauto.
  - intros [[h a]|g];[now exists []|exact (proj1 (@unlimited U u v wf) g n)].
Qed.

Theorem increase U u v : vlevel_wf U v ->
  (free U u v = true <-> exists xs, val xs u = 0 /\ val [] v < val xs v).
Proof.
  intro wf.
  change (free U u v = true <-> direct u v (S (val [] v))).
  rewrite (@optimum U u v wf (S (val [] v))). intuition lia.
Qed.

Theorem symbolic U u v : vlevel_wf U v -> free U u v = true ->
  Forall (vlevel_wf 1) (parameters U u) /\
  ceiling (restrict_to U u u) = Some 0 /\ ceiling (restrict_to U u v) = None.
Proof.
  intros wf f. unfold free in f. apply andb_true_iff in f as [z big]. apply Nat.eqb_eq in z.
  split;[apply scoped|]. split;[|destruct (ceiling _);congruence].
  apply ceiling_some. intro xs. rewrite strat_numeral_eval.
  unfold restrict_to. rewrite vlevel_inst_eval. apply realizes,z.
Qed.

Print Assumptions zero.
Print Assumptions scoped.
Print Assumptions coordinate.
Print Assumptions realizes.
Print Assumptions mono.
Print Assumptions covers.
Print Assumptions at_origin.
Print Assumptions unlimited.
Print Assumptions flat.
Print Assumptions optimum.
Print Assumptions increase.
Print Assumptions symbolic.
