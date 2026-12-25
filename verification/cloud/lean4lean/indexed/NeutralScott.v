From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy SemanticModel.
From Joint Require Import Arrows Universal WeakHead LabelledProgram ArrowReader ArrowMachine
  BottomView PrefixMatchAlias SeedTower ComposeData PickTable NeutralRead NeutralCost.
From Joint Require PickRun PolicyImage PolicyTrace ComposeImage NeutralRun.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.
From Joint Require Reduction Scott BottomRawInfer NeutralImage.
Section Tests.
Variables (ns:list name) (a:Arrows.tree) (env:environment) (xs:rows)
  (w:word) (d:nat) (r:word).
Hypotheses (sel:accept ns a env=Some xs) (ok:below (length xs) w)
  (summary:plan (costs xs) w=(d,r)).
Variable colour:tm unit -> tm Arrows.tree.
Hypothesis erase:forall t,forget (colour t)=t.

Definition succeeds t :=
  exists f y,whnf f env [] empty_context (calls ns w (body (colour t)))=Accept y.
Definition reflects := forall t,Arrows.scoped 0 t -> (succeeds t <-> wh_halts t).
Definition separates := succeeds Reduction.identity /\ ~succeeds Reduction.omega.
Definition transparent := d<normal_whnf_rounds /\ r=[].

Theorem observes t : Arrows.scoped 0 t ->
  (succeeds t <-> d<normal_whnf_rounds /\ (r<>[] \/ wh_halts t)).
Proof.
  intro sc. assert (sc':Arrows.scoped 0 (colour t)).
  { apply (proj1 (scoped_label (fun _=>tt) (colour t) 0)).
    change (Arrows.scoped 0 (forget (colour t))). now rewrite erase. }
  assert (pg:program empty_context (body (colour t))).
  { exists 0,BottomWorld.bottom,(colour t). split;[intros i lt;lia|auto]. }
  unfold succeeds,body.
  rewrite (@NeutralImage.halts ns a env xs w d r sel ok summary [] empty_context
    BottomWorld.bottom (colour t) pg (BottomRawInfer.support env (colour t))).
  now rewrite erase.
Qed.

Theorem probes : (reflects <-> separates) /\ (separates <-> transparent).
Proof.
  assert (id:Arrows.scoped 0 Reduction.identity) by (cbn;lia).
  assert (loop:Arrows.scoped 0 Reduction.omega) by (cbn;lia).
  assert (test:separates <-> transparent).
  { unfold separates,transparent. rewrite (observes id),(observes loop).
    pose proof Scott.identity_halts. pose proof Scott.omega_never.
    split.
    - intros [[room _] fails]. split;[exact room|].
      destruct r;[reflexivity|exfalso;apply fails;split;[exact room|left;discriminate]].
    - intros [room eq]. rewrite eq. tauto. }
  split;[|exact test]. split.
  - intro all. unfold separates. rewrite (all _ id),(all _ loop).
    exact (conj Scott.identity_halts Scott.omega_never).
  - intro enough. apply test in enough as [room clear]. intros t sc.
    rewrite (observes sc),clear. tauto.
Qed.

(** A closed discriminator must select an observationally equivalent
    continuation on the code of every closed self-application. *)
Definition answers q := forall t, Arrows.scoped 0 t ->
  forall u v, Arrows.scoped 0 u -> Arrows.scoped 0 v ->
    (succeeds (app t (Scott.code t)) ->
      (succeeds (Scott.test q (Scott.code t) u v) <-> succeeds u)) /\
    (~succeeds (app t (Scott.code t)) ->
      (succeeds (Scott.test q (Scott.code t) u v) <-> succeeds v)).

Theorem classifier q : Arrows.scoped 0 q -> (answers q <-> ~transparent).
Proof.
  intro hq. split.
  - intros decision room. apply (Scott.no_decider hq).
    pose proof (proj2 (proj1 probes) (proj2 (proj2 probes) room)) as all.
    intros t ht u v hu hv. specialize (decision t ht u v hu hv).
    assert (test:Arrows.scoped 0 (Scott.test q (Scott.code t) u v))
      by exact (conj (conj (conj hq (Scott.code_closed t)) hu) hv).
    rewrite (all _ test),(all _ hu),(all _ hv),
      (all (app t (Scott.code t)) (conj ht (Scott.code_closed t))) in decision.
    exact decision.
  - intros flat t ht u v hu hv.
    assert (test:Arrows.scoped 0 (Scott.test q (Scott.code t) u v))
      by exact (conj (conj (conj hq (Scott.code_closed t)) hu) hv).
    rewrite (observes test),(observes hu),(observes hv).
    unfold transparent in flat. destruct r as [|i tail];[tauto|].
    assert (i::tail<>[]) by discriminate. tauto.
Qed.
End Tests.
Print Assumptions observes.
Print Assumptions probes.
Print Assumptions classifier.
