(** With one outside slot, a probe supported on that slot and
    the signal, with the signal weakly largest, can see at most the
    corresponding ordinary signal ticket. Reserve two such probes,
    the point and marker probes, the high line and the origin. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel.
From Joint Require Import Spectrum Unbounded Numerical StratClosed LimitDecl
  MultiDecl FlexDecl SharedDecl SharedTransfer SharedLevel SharedSearch SharedBounds
  SharedSpectrum ZeroFace SparseGate SparseQueries HiddenModel HiddenCount
  SupportWeight WinnerPeak WinnerCount WinnerLower WindowCount MarkerCount
  MarkerWorld MarkerModel SignalRoute FlatList TripleRow.
From Joint Require MarkerRepair MarkerSplit GuardDrop PeakSplit DeepLower
  FlatPrice HeightPair TriplePack TripleShape.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.
Local Abbreviation val := vlevel_eval.

Definition mark h D x :=
  (if list_eq_dec Bool.bool_dec (code h x) (repeat true h) then true else false)
    && (nth (h+1) x 0 <? D+nth 0 x 0+1).

Definition side h x :=
  val x (peak h)=0 /\ 0<nth h x 0 /\ nth h x 0<=nth (h+1) x 0.

Lemma mark_on h D x :
  mark h D x=true <-> code h x=repeat true h /\ nth (h+1) x 0<=D+nth 0 x 0.
Proof.
  unfold mark. rewrite andb_true_iff,Nat.ltb_lt.
  destruct (list_eq_dec _ _ _);split;intros [f l];split;congruence || lia.
Qed.

Lemma quiescent h x : val x (peak h)=0 -> code h x=repeat false h.
Proof.
  induction h as [|h ih];[reflexivity|]. cbn [peak vlevel_eval code repeat].
  intro off. rewrite (ih ltac:(lia)),(proj2 (Nat.ltb_ge 0 (nth h x 0)) ltac:(lia)). reflexivity.
Qed.

Lemma side_mask h x : side h x -> code (width h 1) x=mask h 1 0 true.
Proof.
  intros (off & y & t).
  assert (zero:val (line h 1 0 1) (peak h)=0).
  { apply Nat.le_antisymm;[|lia]. apply peak_cap. intros i lt.
    rewrite SignalRoute.side by lia. destruct (Nat.eqb_spec i (h+0)),(Nat.eqb_spec i (h+1));lia. }
  unfold mask,width. rewrite Nat.add_1_r in *. cbn [code].
  rewrite (quiescent off),(quiescent zero).
  rewrite !SignalRoute.side by lia.
  rewrite (proj2 (Nat.ltb_lt _ _) y),(proj2 (Nat.ltb_lt 0 (nth (S h) x 0)) ltac:(lia)).
  rewrite Nat.add_0_r,Nat.add_1_r,!Nat.eqb_refl.
  rewrite (proj2 (Nat.eqb_neq (S h) h) ltac:(lia)). reflexivity.
Qed.

Theorem only h t x : side h x -> sees h 1 t x -> t=pulsewin h 1 0.
Proof.
  intros pair seen. destruct t as [[] [w i]].
  - apply exterior in seen as [<- hit].
    assert (eq:i=h+1).
    { destruct (Nat.eq_dec i (h+1)) as [eq|ne];[assumption|].
      pose proof (@WinnerPeak.included (width h 1) i (h+1) x ltac:(unfold width;lia) ltac:(lia)).
      destruct pair as (off & y & t). unfold width in *. rewrite Nat.add_1_r in *.
      cbn [peak vlevel_eval] in hit. lia. }
    now rewrite eq,(side_mask pair).
  - apply interior in seen as [_ hit]. destruct pair as [off _]. lia.
Qed.

Lemma misses h x : 0<h -> side h x ->
  code h x<>repeat true h /\ val x (peak (h+1))<>0.
Proof.
  intros pos (off & on & _). split.
  - rewrite (quiescent off). destruct h;[lia|discriminate].
  - pose proof (@peak_lower (h+1) x h ltac:(lia)). lia.
Qed.

Lemma apart h t s x : sees h 1 t x -> sees h 1 s x -> t=s.
Proof.
  destruct t as [[] [w i]],s as [[] [v j]];intros a b.
  - apply exterior in a as [<- e],b as [<- f].
    now rewrite (@WinnerLower.unique _ _ _ _ e f).
  - exfalso. exact (@MarkerRepair.separate h 1 _ _ _ _ _ a b).
  - exfalso. exact (@MarkerRepair.separate h 1 _ _ _ _ _ b a).
  - apply interior in a as [<- e],b as [<- f].
    now rewrite (@WinnerLower.unique _ _ _ _ e f).
Qed.

Definition remaining h :=
  remove PeakSplit.eqtag (pulsewin h 1 0) (tickets h 1).

Lemma count h : MarkerSplit.charge h 1<=S (length (remaining h)).
Proof.
  unfold MarkerSplit.charge,remaining. rewrite <-MarkerCount.count.
  pose proof (MarkerCount.distinct h 1) as distinct.
  induction distinct as [|t ts free nd ih];[cbn;lia|].
  cbn [remove]. destruct (PeakSplit.eqtag _ _) as [->|ne].
  - rewrite notin_remove by assumption. apply Nat.le_refl.
  - cbn [length]. lia.
Qed.

Definition complement h D qs :=
  filter (fun x=>negb (mark h D x)) qs.

Lemma parts h D qs :
  length (filter (mark h D) qs)+length (complement h D qs)=length qs.
Proof.
  unfold complement. induction qs as [|x xs ih];[reflexivity|].
  cbn [filter]. destruct (mark h D x);cbn [negb length];lia.
Qed.

Lemma excluded h D qs x :
  In x qs -> ~ (code h x=repeat true h /\ nth (h+1) x 0<=D+nth 0 x 0) ->
  In x (complement h D qs).
Proof.
  intros mem off. apply filter_In. split;[assumption|].
  apply negb_true_iff,Bool.not_true_is_false. now rewrite mark_on.
Qed.

Lemma pack h D qs read xs :
  0<h -> width h 1<D -> works h 1 D qs read ->
  (forall u,In u qs -> code h u<>repeat true h ->
     val u (peak (h+1))<>0 -> ~side h u -> In u xs) ->
  MarkerSplit.charge h 1<=S (length xs).
Proof.
  intros pos deep ok keep.
  apply (Nat.le_trans _ _ _ (count h)). apply le_n_S.
  apply (@WinnerCount.pack _ _ (sees h 1) (remaining h)).
  - unfold remaining. pose proof (MarkerCount.distinct h 1) as nd.
    induction nd as [|t ts free nd ih];[constructor|].
    cbn [remove]. destruct (PeakSplit.eqtag _ _);[assumption|].
    constructor;[intro mem;apply in_remove in mem;tauto|assumption].
  - intros t s x _ _ a b. exact (@apart h t s x a b).
  - intros t member. apply in_remove in member as [listed ne].
    destruct (@DeepLower.ordinary h 1 D qs read pos deep ok t listed) as (x & mem & hit).
    exists x. split;[|exact hit]. apply keep;[assumption|now apply (GuardDrop.missing listed hit)| |].
    + intro zero. exact (@DeepLower.no_origin h 1 t x zero hit).
    + intro pulse. apply ne. exact (@only h t x pulse hit).
Qed.

Theorem combine h D qs read :
  0<h -> S (S (width h 1))<=D -> works h 1 D qs read ->
  h+1<=length (filter (mark h D) qs) ->
  (exists x y,In x qs /\ In y qs /\ x<>y /\ side h x /\ side h y) ->
  MarkerSplit.charge h 1+h+4<=length qs.
Proof.
  intros pos deep ok many (x & y & inx & iny & ne & sx & sy).
  destruct (@DeepLower.high_line h 1 D qs read pos ltac:(lia) ok)
    as (p & inp & full & _ & _ & high).
  destruct (@FlatPrice.origin h 1 D qs read ltac:(lia) ok) as (z & inz & zero).
  pose proof (@DeepLower.no_full h 1 z pos zero) as empty.
  destruct (@misses h x pos sx) as [offx livex].
  destruct (@misses h y pos sy) as [offy livey].
  set (rest:=complement h D qs).
  assert (ip:In p rest) by (apply excluded;[assumption|intros [_ lo];lia]).
  assert (iz:In z rest) by (apply excluded;tauto).
  assert (ix:In x rest) by (apply excluded;tauto).
  assert (iy:In y rest) by (apply excluded;tauto).
  destruct (@DeepLower.remove_one p rest ip) as (ps & lp & kp).
  destruct (@DeepLower.remove_one z ps (kp z iz ltac:(congruence))) as (zs & lz & kz).
  destruct (@DeepLower.remove_one x zs (kz x (kp x ix ltac:(congruence)) ltac:(congruence)))
    as (xs & lx & kx).
  destruct (@DeepLower.remove_one y xs (kx y (kz y (kp y iy ltac:(congruence))
    ltac:(congruence)) ltac:(congruence))) as (ys & ly & ky).
  assert (room:MarkerSplit.charge h 1<=S (length ys)).
  { apply (@pack h D qs read ys pos ltac:(lia) ok).
    intros u mem missing live no.
    apply ky;[apply kx;[apply kz;[apply kp;[apply excluded;tauto|]|]|]|];congruence. }
  pose proof (@parts h D qs). unfold rest in *. lia.
Qed.

Print Assumptions mark_on.
Print Assumptions quiescent.
Print Assumptions side_mask.
Print Assumptions only.
Print Assumptions misses.
Print Assumptions apart.
Print Assumptions count.
Print Assumptions parts.
Print Assumptions excluded.
Print Assumptions pack.
Print Assumptions combine.
