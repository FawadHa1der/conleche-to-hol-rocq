(** Exact local price and typed readback from the original certificate.
    The frame need only appear after normalizing the open outer body.
    Equality here is on emitted syntax, allowing different leaf labels. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations SemanticModel
  DeclarativeTyping TypingLemmas SubstTheory StrongTyping PatternConfluence
  EnvDeclTheory InjectivityPreservation.
From Joint Require Import Arrows WeakHead LabelledProgram CallReader ArrowReader ArrowMachine
  BottomWorld BottomView PrefixMatchBridge.
From Joint Require AtomProof DLeafSimple DLeafMachine DLeafDecide
  SafeBeta BottomProgram BottomNormal.
From Relay Require GraphResult.
From Least Require DomainRun Install Compute.
From Weave Require Frame Pair PairCert.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.
Local Abbreviation derives := (Arrows.typed (DLeafSimple.compatible bit)).

Definition term a t p xs:=Frame.feed (DomainRun.applied a t p) xs.

Theorem curve G a b d t p xs :
  derives [a] t b -> derives [b] (Frame.frame xs) d -> derives G p a -> Frame.closed xs ->
  forall env ps f,whnf f env ps (ctx G) (body (term a t p xs))=
    if Compute.need G (term a t p xs)<=?f
    then Accept (Compute.output G (term a t p xs)) else Decline OutOfFuel.
Proof.
  intros fn outer arg all env ps f.
  exact (@Compute.exact G _ _ (@Frame.checked G a b d t p xs fn outer arg all)
    env ps _ f (@GraphResult.bindings G)).
Qed.

Lemma weaken a t b G : derives [a] t b -> derives (a::G) t b.
Proof.
  intro ty. apply AtomProof.of_synth.
  change (DLeafDecide.synth bit ([a]++G) t=Some (DLeafSimple.classify bit b)).
  rewrite Install.context by exact (DLeafMachine.scope ty). now apply DLeafDecide.computes.
Qed.

Lemma normal_form b d r v : derives [b] r d -> Arrows.scoped 1 v ->
  Compute.output [b] r=body v ->
  forall E G, VWHRedS E 0 vpat_empty (telescope (b::G)) (labelled B r) (labelled B v).
Proof.
  intros ty sc eq E G.
  pose proof (@Compute.exact [b] r d ty [] [] _ (Compute.need [b] r)
    (@GraphResult.bindings [b])) as run.
  rewrite Nat.leb_refl in run.
  destruct (proj1 (@result_image [] [] (ctx [b]) 1 bottom B r (Compute.output [b] r)
      (@GraphResult.bindings [b]) (DLeafMachine.scope ty) (readable [] _))
      (ex_intro _ _ run)) as (w&path&printed&_).
  pose proof (@label_scope_steps 1 _ _ (DLeafMachine.scope ty) path) as sw.
  pose proof (@emit_read [] v 1 bottom B (readable [] _) sc) as right.
  pose proof (@emit_read [] w 1 bottom B (readable [] _) sw) as left.
  change (read [] 1 (body v)=Some (labelled B v)) in right. rewrite <-eq,printed,left in right.
  injection right as <-. rewrite labelled_wh_image. now exists w.
Qed.

Section Rows.
Variables (a b d:tree) (t r:tm tree) (tr:list VDecl) (E:VEnv).
Hypothesis state:certified (Pair.rows a b d t r) tr E.
Let wf:=VEnvDeclsWF_to_VEnvWF (history state).
Let inj:=PrefixMatchBridge.safe state.
Let both:=proj1 (@PairCert.cert a b d t r) (ex_intro _ tr (ex_intro _ E state)).

Lemma reduced v G : Arrows.scoped 1 v -> Compute.output [b] r=body v ->
  VIsDefEq E 0 (telescope (b::G)) (labelled B r) (labelled B v) (A d).
Proof.
  intros sc eq. exact (@SafeBeta.safe_wh_star E wf inj 0 _ _ _ _
    (valid wf 0 (b::G)) (@normal_form b d r v (proj2 both) sc eq E G)
    (@BottomProgram.sound E wf 0 _ _ _ (@weaken b r d G (proj2 both)))).
Qed.

Lemma frame_type xs : Frame.closed xs -> Compute.output [b] r=body (Frame.frame xs) ->
  derives [b] (Frame.frame xs) d.
Proof.
  intros all eq.
  apply (proj1 (@BottomProgram.exact_type E wf inj 0 [b] _ d)).
  exact (VIsDefEq_refl_r (@reduced _ [] (Frame.scoped all) eq)).
Qed.

Variables (G:list tree) (p:tm tree) (xs:list (tm tree)).
Hypotheses (arg:derives G p a) (all:Frame.closed xs) (eq:Compute.output [b] r=body (Frame.frame xs)).
Local Abbreviation v:=(Frame.frame xs).
Local Abbreviation app_t:=(DomainRun.applied a t p).
Local Abbreviation request:=(PairCert.invoke (labelled B p)).

Theorem source : VIsDefEq E 0 (telescope G) request (labelled B (term a t p xs)) (A d).
Proof.
  pose proof (@BottomProgram.sound E wf 0 G p a arg) as input.
  pose proof (@PairCert.unfold_both a b d t r tr E state G p input) as opened.
  assert (tp:derives G app_t b).
  { apply (@elimT _ _ a);[|assumption]. apply introT,weaken. exact (proj1 both). }
  pose proof (@BottomProgram.sound E wf 0 G _ b tp) as operand.
  pose proof (VDF_lamDF (@BottomWorld.formed E wf 0 (telescope G) b)
    (@reduced v G (Frame.scoped all) eq)) as lam.
  pose proof (VDF_appDF lam operand) as args. rewrite BottomWorld.fixed in args.
  pose proof (@PairCert.beta a b d t r tr E state G b d v app_t (frame_type all eq) operand) as apply_row.
  unfold Frame.frame in apply_row.
  rewrite Frame.plug in apply_row by exact all.
  exact (VDF_trans opened (VDF_trans args apply_row)).
Qed.

Theorem preserves env ps f y :
  whnf f env ps (ctx G) (body (term a t p xs))=Accept y ->
  exists v, y=body v /\ read ps (length G) y=Some (labelled B v) /\
    derives G v d /\ VIsDefEq E 0 (telescope G) request (labelled B v) (A d) /\
    forall pat,VWHNF E 0 pat (telescope G) (labelled B v).
Proof.
  intro run. pose proof (VIsDefEq_refl_r source) as start.
  destruct (@BottomNormal.preserves E wf inj 0 G (term a t p xs) env ps (ctx G) f y
    (@GraphResult.bindings G) (ex_intro _ (A d) start) run)
    as (w&written&parsed&_&results&done).
  pose proof (results _ start) as final.
  exists w. split;[exact written|]. split;[exact parsed|]. split.
  - exact (proj1 (@BottomProgram.exact_type E wf inj 0 G w d) (VIsDefEq_refl_r final)).
  - split;[exact (VDF_trans source final)|intro pat;exact (proj2 (done pat))].
Qed.
End Rows.

Print Assumptions curve.
Print Assumptions weaken.
Print Assumptions normal_form.
Print Assumptions reduced.
Print Assumptions frame_type.
Print Assumptions source.
Print Assumptions preserves.
