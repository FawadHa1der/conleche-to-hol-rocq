(** A conclusive answer describes the original checker, for every
    labelling of closed source terms that erases back to the input. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Joint Require Import Arrows WeakHead LabelledProgram ArrowMachine BottomView.
From Joint Require Scott Reduction BottomRawInfer.
From Front Require Import HeadScan HeadStep.
From Front Require HeadExact.
From Bridge Require Chronology Observe.
From Live Require Probe.
From Peel Require Refine Stable Outcomes Diagonal.
From Zeta Require LetCases.
From Relay Require Rewrite Site.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition probe limit env w:=Refine.run (Rewrite.table limit env) w.
Local Abbreviation closed := (@Arrows.scoped unit 0).
Local Abbreviation pass := (Probe.Known Observe.Pass).

Section Site.
Variables (k:Rewrite.budget) (env:environment) (w:list name).
Hypothesis ord:Chronology.ordered env.
Local Abbreviation plan := (Rewrite.table k env).

Lemma compare f ps g t : probe k env w<>None -> program g (body t) ->
  whnf f env ps g (wrap w (body t))=whnf f plan ps g (wrap w (body t)).
Proof.
  intros found pg. destruct f as [|f];[reflexivity|].
  unfold probe in found. apply (proj1 (@Stable.normal plan w (@Rewrite.chronological k _ ord))) in found.
  unfold whnf,checker. rewrite !HeadExact.supported,!BottomRawInfer.support.
  exact (@Site.rounds k NormalReduction env ps g w _ normal_whnf_rounds f ord found pg).
Qed.

Theorem outputs o ps g t y : probe k env w=Some o -> program g (body t) ->
  ((exists f,whnf f env ps g (wrap w (body t))=Accept y) <-> Probe.result_at o (body t) y).
Proof.
  intros hit pg. assert (ready:probe k env w<>None) by congruence.
  unfold probe in hit. rewrite Refine.fast in hit by exact (@Rewrite.chronological k _ ord).
  rewrite <-(@Outcomes.outputs plan w o ps g _ y hit pg (BottomRawInfer.support _ _)).
  split;intros [f yes];exists f;[rewrite <-compare|rewrite compare];assumption.
Qed.

Variable colour:tm unit -> tm Arrows.tree.
Hypothesis erase:forall t,forget (colour t)=t.

Theorem observes o : probe k env w=Some o ->
  forall t,closed t -> (Observe.succeeds env w colour t <-> Probe.predicts o (wh_halts t)).
Proof.
  intros hit t scope. assert (ready:probe k env w<>None) by congruence.
  unfold probe in hit. rewrite Refine.fast in hit by exact (@Rewrite.chronological k _ ord).
  rewrite <-(@Outcomes.observes plan w o colour erase hit t scope).
  pose proof (@LetCases.local_program colour t erase scope) as pg.
  unfold Observe.succeeds. split;intros (f & y & yes);exists f,y;
    [rewrite <-compare|rewrite compare];assumption.
Qed.

Theorem test o : probe k env w=Some o ->
  (Observe.reflects env w colour <-> o=pass) /\
  (Observe.separates env w colour <-> o=pass) /\
  (Diagonal.constant env w colour <-> o<>pass).
Proof.
  intro hit. pose proof (@observes o hit) as obs.
  assert (id:closed Reduction.identity) by (cbn;lia).
  assert (loop:closed Reduction.omega) by (cbn;lia).
  assert (cut:Observe.separates env w colour <-> o=pass).
  { unfold Observe.separates. rewrite (obs _ id),(obs _ loop).
    pose proof Scott.identity_halts. pose proof Scott.omega_never.
    destruct o as [[| |]|];cbn [Probe.predicts Observe.predicts];intuition discriminate. }
  split.
  - split.
    + intro all. apply cut. unfold Observe.separates. rewrite (all _ id),(all _ loop).
      exact (conj Scott.identity_halts Scott.omega_never).
    + intros -> t sc. exact (obs t sc).
  - split;[exact cut|]. split.
    + intros eq yes. destruct (proj2 cut yes) as [one two]. exact (two (proj1 (eq _ _ id loop) one)).
    + intros ne t u sc su. rewrite (obs _ sc),(obs _ su).
      destruct o as [[| |]|];[contradiction|reflexivity|reflexivity|reflexivity].
Qed.

Theorem diagonal o : probe k env w=Some o -> forall d,closed d ->
  (Diagonal.answers env w colour d <-> o<>pass).
Proof.
  intros hit d hd. destruct (@test o hit) as [reflect [_ fixed]].
  split.
  - intros yes eq. exact (@Diagonal.obstruction env w colour d hd (proj2 reflect eq) yes).
  - intros neq t ht a b ha hb. apply fixed in neq.
    assert (check:closed (Scott.test d (Scott.code t) a b))
      by exact (conj (conj (conj hd (Scott.code_closed t)) ha) hb).
    split;intros;[exact (neq _ _ check ha)|exact (neq _ _ check hb)].
Qed.
End Site.

Theorem admitted f rs env k w o colour :
  check_declarations f [] rs=Accept env -> (forall t,forget (colour t)=t) ->
  probe k env w=Some o ->
  (Observe.reflects env w colour <-> o=pass) /\
  (forall d,closed d -> (Diagonal.answers env w colour d <-> o<>pass)).
Proof.
  intros ok erase hit. pose proof (@Chronology.chronological f rs env ok) as ord.
  exact (conj (proj1 (@test k env w ord colour erase o hit)) (@diagonal k env w ord colour erase o hit)).
Qed.

Print Assumptions compare.
Print Assumptions outputs.
Print Assumptions observes.
Print Assumptions test.
Print Assumptions diagonal.
Print Assumptions admitted.
