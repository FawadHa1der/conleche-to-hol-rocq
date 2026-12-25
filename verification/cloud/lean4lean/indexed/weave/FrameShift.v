(** Local inlining charges the beta prefix sequentially. The argument
    must have application shape so the prefix cannot absorb a lambda
    from the argument into its last batch. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker EagerPolicy WhnfPolicy SemanticModel
  PatternConfluence EnvDeclTheory.
From Joint Require Import Arrows LabelledProgram ArrowReader ArrowMachine BottomWorld BottomView.
From Joint Require PolicyCore DLeafSimple DLeafMachine BottomRawInfer.
From Relay Require GraphResult.
From Least Require DomainRun Compute.
From Weave Require Frame FrameCost Prefix PairCert.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.
Local Abbreviation derives := (Arrows.typed (DLeafSimple.compatible bit)).

Lemma prefix k b r u v xs :
  Prefix.trace k (body r) (body (Frame.frame xs)) -> Frame.closed xs ->
  forall env ps g f,
    core f env ps g (body (DomainRun.applied b r (Arrows.app u v)))=
    core (f-S k) env ps g (body (Frame.feed (Arrows.app u v) xs)).
Proof.
  intros tr all env ps g [|f];[reflexivity|]. rewrite DomainRun.contract.
  pose proof (@Prefix.plug NormalReduction env ps g (body u) (body v) k _ _ tr f) as run.
  assert (swap:forall t, instantiate (body t) (EApp (body u) (body v))=
    body (Arrows.sub 0 (Arrows.app u v) t)) by
    (intro t;symmetry;exact (emit_beta bottom t (Arrows.app u v))).
  rewrite !swap in run. unfold Frame.frame in run. rewrite Frame.plug in run by assumption. exact run.
Qed.

Section Row.
Variables (G:list tree) (b d:tree) (r u v:tm tree) (xs:list (tm tree)).
Hypotheses (outer:derives [b] r d) (arg:derives G (Arrows.app u v) b)
  (all:Frame.closed xs) (eq:Compute.output [b] r=body (Frame.frame xs)).
Local Abbreviation input:=(DomainRun.applied b r (Arrows.app u v)).
Local Abbreviation residual:=(Frame.feed (Arrows.app u v) xs).

Lemma checked : derives G input d.
Proof. apply (@elimT _ _ b);[apply introT,FrameCost.weaken|];assumption. Qed.

Theorem shift env ps f :
  whnf f env ps (ctx G) (body input)=
  whnf (f-S (Prefix.ticks b r)) env ps (ctx G) (body residual).
Proof.
  assert (inp:program (ctx G) (body input)) by
    (exists (length G),bottom,input;exact (conj (@GraphResult.bindings G)
      (conj (DLeafMachine.scope checked) eq_refl))).
  assert (out:program (ctx G) (body residual)) by
    (exists (length G),bottom,residual;exact (conj (@GraphResult.bindings G)
      (conj (@Frame.scope _ _ _ (DLeafMachine.scope arg) all) eq_refl))).
  rewrite !public_core by (assumption || apply BottomRawInfer.support).
  apply prefix;[rewrite <-eq;exact (Prefix.typed outer)|exact all].
Qed.

(** Recover typing from the open computation alone. For the generic
    certificate lemma the identity supplies the unused inner row. *)
Lemma frame_type : derives [b] (Frame.frame xs) d.
Proof.
  assert (id:derives [b] (var 0) b) by (apply Arrows.lookup;reflexivity).
  destruct (proj2 (@PairCert.cert b b d (var 0) r) (conj id outer)) as (tr&E&state).
  exact (@FrameCost.frame_type b b d (var 0) r tr E state xs all eq).
Qed.

Theorem price :
  Compute.need G input=S (Prefix.ticks b r+Compute.need G residual) /\
  Compute.output G input=Compute.output G residual.
Proof.
  pose proof (proj2 (@Frame.replace _ _ d _ _ arg all) frame_type) as ready.
  set (X:=Compute.need G input). set (Y:=Compute.need G residual). set (k:=Prefix.ticks b r).
  assert (curve:forall f,(if X<=?f then Accept (Compute.output G input) else Decline OutOfFuel)=
    if Y<=?f-S k then Accept (Compute.output G residual) else Decline OutOfFuel).
  { intro f. unfold X,Y,k. rewrite <-(@Compute.exact _ _ _ checked [] [] _ f (@GraphResult.bindings G)),
      <-(@Compute.exact _ _ _ ready [] [] _ _ (@GraphResult.bindings G)). apply shift. }
  pose proof (@Compute.exact _ _ _ ready [] [] _ 0 (@GraphResult.bindings G)) as zero.
  fold Y in zero. assert (pos:0<Y) by (destruct Y;[discriminate|lia]).
  pose proof (curve X) as lo. rewrite Nat.leb_refl in lo.
  pose proof (curve (S (k+Y))) as hi.
  destruct (Nat.leb_spec Y (X-S k));[|discriminate].
  destruct (Nat.leb_spec Y (S (k+Y)-S k));[|lia].
  destruct (Nat.leb_spec X (S (k+Y)));[split;[lia|congruence]|discriminate].
Qed.
End Row.

Theorem pair G a b d t r p xs :
  derives [a] t b -> derives [b] r d -> derives G p a ->
  Frame.closed xs -> Compute.output [b] r=body (Frame.frame xs) ->
  Compute.need G (PairCert.inline a b t r p)=S (Prefix.ticks b r+Compute.need G (FrameCost.term a t p xs)) /\
  Compute.output G (PairCert.inline a b t r p)=Compute.output G (FrameCost.term a t p xs).
Proof.
  intros fn outer arg all eq.
  apply (@price G b d r (lam a t) p xs outer);try assumption.
  apply (@elimT _ _ a);[apply introT,FrameCost.weaken|];assumption.
Qed.

Print Assumptions prefix.
Print Assumptions checked.
Print Assumptions shift.
Print Assumptions frame_type.
Print Assumptions price.
Print Assumptions pair.
