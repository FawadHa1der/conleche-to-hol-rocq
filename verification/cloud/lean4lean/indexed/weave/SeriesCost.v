(** Arbitrary closed application frames over an open input. One exact
    threshold for checking, admission and WHNF, modulo the round cap. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations SemanticModel
  DeclarativeTyping TypingLemmas SubstTheory StrongTyping PatternConfluence
  EnvDeclTheory InjectivityPreservation.
From Joint Require Import Arrows WeakHead LabelledProgram CallReader ArrowReader ArrowMachine
  BottomWorld BottomView PrefixMatchBridge.
From LeanPort Require Import WhnfPolicy EagerPolicy.
From Joint Require AtomProof DLeafSimple DLeafMachine DLeafDecide
  SafeBeta BottomProgram BottomNormal.
From Relay Require GraphResult.
From Least Require DomainRun Install Compute.
From Joint Require SpineInfer.
From Weave Require Frame Chain ChainRun SeriesCert SeriesFrame.
From Weave Require Import Series.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.
Local Abbreviation derives := (Arrows.typed (DLeafSimple.compatible bit)).

Definition term ys a t p:=Frame.feed (DomainRun.applied a t p) (Chain.pending ys).
Definition need ys a t p G:=Nat.max (match ys with []=>0|_=>3 end)
  (Compute.need G (term ys a t p)).

Section Rows.
Variables (ds:list item) (tr:list VDecl) (E:VEnv).
Hypothesis state:certified (rows ds) tr E.
Let wf:=VEnvDeclsWF_to_VEnvWF (history state).
Let data:=proj1 (cert ds) (ex_intro _ tr (ex_intro _ E state)).

Lemma source ys n a b t G p d :
  route a (SeriesFrame.chain ys n a b t) d -> incl (SeriesFrame.chain ys n a b t) ds ->
  Forall Chain.closed ys -> derives G p a ->
  VIsDefEq E 0 (telescope G)
    (SpineInfer.readback (path (SeriesFrame.chain ys n a b t)) p)
    (labelled B (term ys a t p)) (A d).
Proof.
  intros way subset all arg.
  induction ys as [|y ys ih] in d,way,subset,all|-*.
  - inversion way;subst.
    assert (mem:In (make n a b t) ds) by (apply subset;now left).
    pose proof (proj1 (Forall_forall Series.valid ds) (proj2 data) _ mem) as ty.
    pose proof (@SeriesCert.delta ds tr E state G _ _ _ _ ty (@installed ds (proj1 data) _ mem)) as op.
    pose proof (VDF_appDF op (@BottomProgram.sound E wf 0 G p a arg)) as eq.
    rewrite BottomWorld.fixed in eq. exact eq.
  - inversion way;subst.
    assert (mem:In (SeriesFrame.pack y) ds) by (apply subset;now left).
    pose proof (proj1 (Forall_forall Series.valid ds) (proj2 data) _ mem) as ty.
    pose proof (@SeriesCert.delta ds tr E state G _ _ _ _ ty (@installed ds (proj1 data) _ mem)) as op.
    assert (tail:incl (SeriesFrame.chain ys n a b t) ds) by (intros i ok;apply subset;now right).
    assert (smaller:route a (SeriesFrame.chain ys n a b t) (Chain.dom y)) by assumption.
    pose proof (ih _ smaller tail (Forall_inv_tail all)) as inner.
    pose proof (VDF_appDF op inner) as outer. rewrite BottomWorld.fixed in outer.
    pose proof (@SeriesCert.beta ds tr E state G (Chain.dom y) (Chain.cod y)
      (Frame.frame (Chain.args y)) _ ty (VIsDefEq_refl_r inner)) as beta.
    unfold Frame.frame in beta. rewrite Frame.plug in beta by exact (Forall_inv all).
    unfold term. rewrite Chain.push,SeriesFrame.append. exact (VDF_trans outer beta).
Qed.
End Rows.

Section Chain.
Variables (ys:list Chain.item) (n:name) (a b:tree) (t:tm tree)
  (G:list tree) (p:tm tree) (d:tree).
Local Abbreviation ds:=(SeriesFrame.chain ys n a b t).
Local Abbreviation request:=(Chain.query ys n p).
Local Abbreviation answer:=(Compute.output G (term ys a t p)).
Local Abbreviation cap:=(whnf_round_limit NormalReduction).
Hypotheses (way:route a ds d) (all:Forall Chain.closed ys).

Section Certified.
Variables (tr:list VDecl) (E:VEnv).
Hypotheses (state:certified (rows ds) tr E) (arg:derives G p a).
Let wf:=VEnvDeclsWF_to_VEnvWF (history state).
Let inj:=PrefixMatchBridge.safe state.
Let data:=proj1 (cert ds) (ex_intro _ tr (ex_intro _ E state)).
Let linked:=@source ds tr E state ys n a b t G p d way (incl_refl _) all arg.

Lemma local_type : derives G (term ys a t p) d.
Proof.
  exact (proj1 (@BottomProgram.exact_type E wf inj 0 G _ d) (VIsDefEq_refl_r linked)).
Qed.

Lemma transfer ps f :
  whnf f (rows ds) ps (ctx G) request=
  if (S (S (length ys))<=?cap) && ChainRun.depth ys f
  then whnf f (rows ds) ps (ctx G) (body (term ys a t p)) else Decline OutOfFuel.
Proof.
  assert (mem:In (make n a b t) ds) by (apply in_or_app;right;now left).
  pose proof (proj1 (Forall_forall Series.valid ds) (proj2 data) _ mem) as ty.
  exact (@ChainRun.public (rows ds) ps (ctx G) n a b t p ys (length G) f (rows ds) ps
    (@SeriesFrame.hit ys n a b t (proj1 data)) (@SeriesFrame.installed ys n a b t (proj1 data))
    all (@GraphResult.bindings G) (DLeafMachine.scope arg) (DLeafMachine.scope ty)).
Qed.

Theorem curve ps f :
  whnf f (rows ds) ps (ctx G) request=
  if (S (S (length ys))<=?cap) && (need ys a t p G<=?f)
  then Accept answer else Decline OutOfFuel.
Proof.
  rewrite transfer,(@Compute.exact G _ _ local_type (rows ds) ps _ f (@GraphResult.bindings G)).
  assert (both:forall u v,(Nat.max u v<=?f)=((u<=?f) && (v<=?f))) by
    (intros u v;apply Bool.eq_true_iff_eq;rewrite Bool.andb_true_iff,!Nat.leb_le;apply Nat.max_lub_iff).
  unfold need. rewrite both.
  destruct (S (S (length ys))<=?cap);[|reflexivity].
  destruct ys;[reflexivity|]. cbn [ChainRun.depth]. now destruct (3<=?f).
Qed.

Theorem preserves ps f y :
  whnf f (rows ds) ps (ctx G) request=Accept y ->
  exists v, y=body v /\ read ps (length G) y=Some (labelled B v) /\
    derives G v d /\ VIsDefEq E 0 (telescope G) (SpineInfer.readback (path ds) p) (labelled B v) (A d) /\
    forall pat,VWHNF E 0 pat (telescope G) (labelled B v).
Proof.
  rewrite transfer. destruct ((_<=?_) && _);[|discriminate].
  intro run. pose proof (VIsDefEq_refl_r linked) as start.
  destruct (@BottomNormal.preserves E wf inj 0 G (term ys a t p) (rows ds) ps (ctx G) f y
    (@GraphResult.bindings G) (ex_intro _ (A d) start) run)
    as (w&written&parsed&_&results&done).
  pose proof (results _ start) as final.
  exists w. split;[exact written|]. split;[exact parsed|]. split.
  - exact (proj1 (@BottomProgram.exact_type E wf inj 0 G w d) (VIsDefEq_refl_r final)).
  - split;[exact (VDF_trans linked final)|intro pat;exact (proj2 (done pat))].
Qed.
End Certified.

Definition charge:=Nat.max (Series.charge ds G p d) (need ys a t p G).
Definition run f y:=exists e, check_declarations f [] (inputs ds)=Accept e /\
  check f e [] (ctx G) request (paint d)=Accept tt /\ whnf f e [] (ctx G) request=Accept y.

Theorem exact f y : run f y <->
  NoDup (names ds) /\ Forall free ds /\ Forall Series.valid ds /\ derives G p a /\
  S (S (length ys))<=cap /\ charge<=f /\ y=answer.
Proof.
  assert (pair:run f y <-> executes ds G p d f /\ whnf f (rows ds) [] (ctx G) request=Accept y).
  { unfold run,executes. rewrite SeriesFrame.query. split.
    - intros (e&install&typed&eval). split;[exists e;auto|].
      apply public in install as (_&_&_&_&->). assumption.
    - intros [(e&install&typed) eval]. exists e. split;[assumption|]. split;[assumption|].
      apply public in install as (_&_&_&_&->). assumption. }
  rewrite pair,(@SeriesCert.exact a ds d G p f way).
  unfold charge. rewrite Nat.max_lub_iff. split.
  - intros [(le&nd&fr&ok&arg) run].
    destruct (proj2 (cert ds) (conj nd ok)) as (tr&E&state).
    rewrite (@curve tr E state arg) in run.
    destruct ((_<=?_) && _) eqn:both;[|discriminate].
    apply andb_true_iff in both as [r h]. apply Nat.leb_le in r,h. injection run as <-. auto 10.
  - intros (nd&fr&ok&arg&r&[le h]&->). split;[auto|].
    destruct (proj2 (cert ds) (conj nd ok)) as (tr&E&state).
    rewrite (@curve tr E state arg),(proj2 (Nat.leb_le _ _) r),(proj2 (Nat.leb_le _ _) h). reflexivity.
Qed.
End Chain.

Print Assumptions source.
Print Assumptions local_type.
Print Assumptions transfer.
Print Assumptions curve.
Print Assumptions preserves.
Print Assumptions exact.
