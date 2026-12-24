(** Exact depth-free recognition at every arity. Height is measured
    on each actual transcript by a function of the answer at zero. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import SemanticModel.
From Joint Require Import SharedLevel OriginAxis ZeroFace ZeroFaceLive AxisPrefix
  AxisPrefixDetect AxisPrefixNormal HiddenModel HiddenCount HiddenSolve.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.
From Joint Require Import UnarySpectrum UnaryBlind UnaryOrigin.

Lemma upper U :
  exists t:machine (minimum U 2), decides U t /\ respects U (demand U) t.
Proof.
  destruct U as [|[|U]].
  - exists (stop true). split.
    + intros v wf. symmetry. apply (proj2 (detect wf)). intros xs gt.
      pose proof (@mono 0 v xs [] wf ltac:(intros;lia)). lia.
    + intros v wf xs m. inversion m.
  - exists unary. exact adaptive.
  - change (exists t:machine (S (S U)+3), decides (S (S U)) t /\ respects (S (S U)) (demand (S (S U))) t).
    replace (S (S U)+3) with (S (S (S U)+2)) by lia.
    exists (blind (S (S U))). split.
    + intros v wf. exact (correct wf).
    + intros v wf xs m i. exact (actual m i).
Qed.

Theorem spectrum U n H :
  ((exists t:machine n, decides U t /\ respects U H t) <->
    minimum U 2 <= n /\ forall c, demand U c <= H c).
Proof.
  split.
  - intros [t [ok low]]. destruct U as [|[|U]].
    + split;[cbn;lia|intro;cbn;lia].
    + exact (single ok low).
    + exact (@many (S (S U)) H n t ltac:(lia) ok low).
  - intros [le height]. induction le as [|n le ih].
    + destruct (upper U) as [t [ok low]]. exists t. split;[assumption|].
      intros v wf xs m i. exact (Nat.le_trans _ _ _ (low v wf xs m i) (height _)).
    + destruct ih as [t [ok low]]. exists (query [] (fun _ => t)).
      split;[exact ok|]. intros v wf xs [<-|m] i.
      * destruct i;cbn;lia.
      * exact (low v wf xs m i).
Qed.

Definition solves_all U n (t:machine n) :=
  forall v, vlevel_wf U v ->
    (run t v = true <-> exists w, vlevel_wf U w /\ simple w = true /\ vlevel_equiv v w).

Lemma meaning U n (t:machine n) : solves_all U t <-> decides U t.
Proof.
  split;intros ok v wf.
  - apply eq_true_iff_eq. rewrite (ok v wf). symmetry. exact (eliminate wf).
  - rewrite (ok v wf). exact (eliminate wf).
Qed.

Theorem cost U n H :
  ((exists t:machine n, solves_all U t /\ respects U H t) <->
    minimum U 2 <= n /\ forall c, demand U c <= H c).
Proof.
  rewrite <- spectrum. split;intros [t [ok cap]];exists t;split;try assumption;now apply meaning.
Qed.

Lemma slate_bound (qs:list (list nat)) :
  exists h, forall xs, In xs qs -> forall i, nth i xs 0 <= h.
Proof.
  induction qs as [|ys qs [h rest]].
  - exists 0. intros xs m. inversion m.
  - assert (next : exists k, forall i, nth i ys 0 <= k).
    { clear. induction ys as [|y ys [k prior]].
      - exists 0. intros [|i];reflexivity.
      - exists (Nat.max y k). intros [|i];cbn [nth];[lia|specialize (prior i);lia]. }
    destruct next as [k first].
    exists (Nat.max h k). intros xs [<-|m] i.
    + specialize (first i). lia.
    + specialize (rest xs m i). lia.
Qed.

(** No finite slate of valuations works, even if the strategy may
    choose adaptively from the slate. *)
Theorem outside U n (t:machine n) qs : 2 <= U -> solves_all U t ->
  ~ (forall v, vlevel_wf U v -> incl (transcript t v) qs).
Proof.
  intros two ok cover. destruct (slate_bound qs) as [h le].
  assert (bounded : respects U (fun _ => h) t).
  { intros v wf xs m i. exact (le xs (cover v wf xs m) i). }
  pose proof (proj2 (many two (proj1 (meaning _ _) ok) bounded) h). lia.
Qed.

Print Assumptions upper.
Print Assumptions spectrum.
Print Assumptions meaning.
Print Assumptions cost.
Print Assumptions slate_bound.
Print Assumptions outside.
