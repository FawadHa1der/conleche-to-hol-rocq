(** For the enlarged fragment a conclusive test has exactly three
    possible halting behaviors. At the reflecting sites the Scott
    diagonal obstruction survives the original LeanPort evaluator. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations.
From Joint Require Import Arrows WeakHead LabelledProgram.
From Joint Require Scott Reduction.
From Bridge Require Observe Chronology.
From Live Require Probe Twins.
From Peel Require Refine Outcomes.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Local Abbreviation closed := (@Arrows.scoped unit 0).
Local Abbreviation pass := (Probe.Known Observe.Pass).
Section Site.
Variables (env:environment) (w:list name) (colour:tm unit->tm Arrows.tree).
Hypothesis erase : forall t,forget (colour t)=t.
Local Abbreviation succeeds := (Observe.succeeds env w colour).
Definition constant := forall t u,closed t -> closed u -> (succeeds t <-> succeeds u).

Lemma probes o : Refine.classify env w=Some o ->
  (Observe.reflects env w colour <-> o=pass) /\
  (Observe.separates env w colour <-> o=pass) /\
  (constant <-> o<>pass).
Proof.
  intro hit. pose proof (@Outcomes.observes env w o colour erase hit) as obs.
  assert (id:closed Reduction.identity) by (cbn;lia).
  assert (loop:closed Reduction.omega) by (cbn;lia).
  assert (test:Observe.separates env w colour <-> o=pass).
  { unfold Observe.separates. rewrite (obs _ id),(obs _ loop).
    pose proof Scott.identity_halts. pose proof Scott.omega_never.
    destruct o as [[| |]|];cbn [Probe.predicts Observe.predicts];intuition discriminate. }
  split.
  - split.
    + intro all. apply test. unfold Observe.separates. rewrite (all _ id),(all _ loop).
      exact (conj Scott.identity_halts Scott.omega_never).
    + intros -> t sc. exact (obs t sc).
  - split;[exact test|]. split.
    + intros eq yes. destruct (proj2 test yes) as [one two]. exact (two (proj1 (eq _ _ id loop) one)).
    + intros ne t u sc su. rewrite (obs _ sc),(obs _ su). destruct o as [[| |]|];[contradiction|reflexivity|reflexivity|reflexivity].
Qed.

(** Both branches are observed through the same site. This weak
    contract merely asks for the selected branch's halting behavior.
    The data are Scott codes supplied by the caller. *)
Definition answers d := forall t,closed t ->
  forall a b,closed a -> closed b ->
  (succeeds (app t (Scott.code t)) ->
    (succeeds (Scott.test d (Scott.code t) a b) <-> succeeds a)) /\
  (~succeeds (app t (Scott.code t)) ->
    (succeeds (Scott.test d (Scott.code t) a b) <-> succeeds b)).

Theorem obstruction d : closed d -> Observe.reflects env w colour -> ~answers d.
Proof.
  intros hd reflect yes. apply (Scott.no_decider hd).
  intros t ht a b ha hb. specialize (yes t ht a b ha hb).
  assert (test:closed (Scott.test d (Scott.code t) a b))
    by exact (conj (conj (conj hd (Scott.code_closed t)) ha) hb).
  rewrite (reflect (app t (Scott.code t)) (conj ht (Scott.code_closed t))),
    (reflect _ test),(reflect _ ha),(reflect _ hb) in yes. exact yes.
Qed.

Theorem sharp o : Refine.classify env w=Some o ->
  forall d,closed d -> (answers d <-> o<>pass).
Proof.
  intros hit d hd. destruct (@probes o hit) as [reflect [_ fixed]].
  split.
  - intros yes eq. exact (@obstruction d hd (proj2 reflect eq) yes).
  - intros neq t ht a b ha hb. apply fixed in neq.
    assert (test:closed (Scott.test d (Scott.code t) a b))
      by exact (conj (conj (conj hd (Scott.code_closed t)) ha) hb).
    split;intros;[exact (neq _ _ test ha)|exact (neq _ _ test hb)].
Qed.

Theorem public f rs o : check_declarations f [] rs=Accept env ->
  Refine.run env w=Some o ->
  (Observe.reflects env w colour <-> o=pass) /\
  (Observe.separates env w colour <-> o=pass) /\
  (forall d,closed d -> (answers d <-> o<>pass)).
Proof.
  intros batch hit. rewrite Refine.fast in hit by exact (@Chronology.chronological f rs env batch).
  destruct (@probes o hit) as [a [b _]]. exact (conj a (conj b (@sharp _ hit))).
Qed.
End Site.

Theorem split_twins colour : (forall t,forget (colour t)=t) ->
  forall d,closed d ->
  ~answers (Twins.env Twins.plain) [Twins.c] colour d /\
   answers (Twins.env Twins.eta) [Twins.c] colour d.
Proof.
  intros erase d hd. destruct Twins.both as [[p _] [q _]].
  destruct Refine.twins as (_&_&old&new).
  rewrite (proj2 (proj2 (@public _ _ colour erase _ _ _ p old)) d hd),
    (proj2 (proj2 (@public _ _ colour erase _ _ _ q new)) d hd).
  split;congruence.
Qed.

Print Assumptions probes.
Print Assumptions obstruction.
Print Assumptions sharp.
Print Assumptions public.
Print Assumptions split_twins.
