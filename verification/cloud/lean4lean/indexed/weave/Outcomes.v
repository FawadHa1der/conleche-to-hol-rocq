(** The public Scott and reflection tests at a pair of definitions or
    at an arbitrary chain. A chain may repeat rows from its table. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax Checker Declarations SemanticModel PatternConfluence WhnfPolicy EagerPolicy.
From Joint Require Import Arrows WeakHead LabelledProgram ArrowReader ArrowMachine BottomWorld BottomView.
From Joint Require DLeafSimple DLeafMachine Scott Reduction.
From Front Require Import HeadScan.
From Bridge Require Observe.
From Live Require Twins.
From Peel Require Diagonal.
From Least Require Compute Resolve.
From Weave Require Dispatch Pair PairCert Frame FrameShift Run Chain ChainHalt Transfer Series SeriesFrame.
From Weave Require Import Witness.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.
Local Abbreviation derives:= (Arrows.typed (DLeafSimple.compatible bit)).

Definition word ys n:=map Chain.key ys++[n].
Lemma query ys n p : wrap (word ys n) (body p)=Chain.query ys n p.
Proof.
  induction ys as [|y ys ih];[reflexivity|].
  change (EApp (EConst (Chain.key y) []) (wrap (word ys n) (body p))=Chain.query (y::ys) n p). now rewrite ih.
Qed.

Section Colour.
Variable colour:tm unit->tm tree.
Hypothesis erase:forall p,forget (colour p)=p.

Lemma scoped p : Arrows.scoped 0 p -> Arrows.scoped 0 (colour p).
Proof.
  intro sc. apply (proj1 (scoped_label (fun _=>tt) _ _)).
  change (Arrows.scoped 0 (forget (colour p))). now rewrite erase.
Qed.

Theorem pair a u d t r xs env : Dispatch.installed a u d t r env ->
  derives [a] t u -> derives [u] r d -> Frame.closed xs ->
  Compute.output [u] r=body (Frame.frame xs) ->
  Transfer.resolved env [Twins.c;Twins.z] colour True (Compute.output [a] (Frame.feed t xs)).
Proof.
  intros hit fn outer all eq.
  apply (@Transfer.classify env _ colour True a d _ I erase
    (@Frame.typed a u d t xs fn (@FrameShift.frame_type u d r xs outer all eq) all)).
  intros p cp. unfold Observe.succeeds.
  change (wrap _ _) with (Pair.query (colour p)).
  rewrite (@Run.halts a u d t r env [] empty_context (colour p) xs hit outer all eq
    (DLeafMachine.scope fn) (scoped p cp)). now rewrite erase.
Qed.

Theorem chain env ys n a u t d :
  Chain.hit env n a u t -> Forall (Chain.installed env) ys -> Forall Chain.closed ys ->
  Series.route a (SeriesFrame.chain ys n a u t) d ->
  Forall Series.valid (SeriesFrame.chain ys n a u t) ->
  Transfer.resolved env (word ys n) colour (S (S (length ys))<=whnf_round_limit NormalReduction)
    (Compute.output [a] (Frame.feed t (Chain.pending ys))).
Proof.
  intros hit rows all way valid.
  assert (fn:derives [a] t u).
  { apply Forall_app in valid as [_ one]. exact (Forall_inv one). }
  assert (law:forall p,Arrows.scoped 0 p ->
    (Observe.succeeds env (word ys n) colour p <->
     S (S (length ys))<=whnf_round_limit NormalReduction /\
     wh_halts (Arrows.sub 0 p (forget (Frame.feed t (Chain.pending ys)))))).
  { intros p cp. unfold Observe.succeeds. setoid_rewrite query.
    rewrite (@ChainHalt.halts env [] empty_context n a u t (colour p) ys hit rows all
      (DLeafMachine.scope fn) (scoped p cp)). now rewrite erase. }
  destruct (le_dec (S (S (length ys))) (whnf_round_limit NormalReduction)) as [yes|no].
  - apply (@Transfer.classify env _ colour _ a d _ yes erase
      (@SeriesFrame.assembled ys n a u t d way valid all)).
    intros p cp. rewrite (law p cp). tauto.
  - apply Transfer.overflow;[exact no|]. intros p cp. rewrite (law p cp). tauto.
Qed.

Local Abbreviation at_site t r:=(Pair.rows b op b t r).
Local Abbreviation path:=([Twins.c;Twins.z]).

Theorem opposed r : r=test \/ r=delay ->
  Observe.reflects (at_site keep r) path colour /\
  ~Observe.reflects (at_site drop r) path colour /\
  (forall d,Arrows.scoped 0 d -> ~Diagonal.answers (at_site keep r) path colour d) /\
  (forall d,Arrows.scoped 0 d -> Diagonal.answers (at_site drop r) path colour d).
Proof.
  intro rt.
  destruct (@pair b op b keep r xs _ (Pair.installed b op b keep r) (inner (or_introl eq_refl))
    (outer rt) closed (result rt)) as (left&_&lflat&lans&_).
  destruct (@pair b op b drop r xs _ (Pair.installed b op b drop r) (inner (or_intror eq_refl))
    (outer rt) closed (result rt)) as (right&_&rflat&rans&_).
  destruct separate as (_&_&k&z). rewrite k in left,lflat. rewrite z in right,rflat.
  split;[apply left;auto|]. split;[rewrite right;intros [_ bad];discriminate|].
  split;intros d cd.
  - rewrite (lans d cd),lflat. intuition discriminate.
  - rewrite (rans d cd),rflat. right. reflexivity.
Qed.
End Colour.

Print Assumptions query.
Print Assumptions scoped.
Print Assumptions pair.
Print Assumptions chain.
Print Assumptions opposed.
