(** The installed pair uses the maximum of the dispatch and residual
    depths, while inlining adds their sequential beta costs. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy SemanticModel
  DeclarativeTyping TypingLemmas SubstTheory StrongTyping PatternConfluence
  EnvDeclTheory InjectivityPreservation.
From Joint Require Import Arrows WeakHead LabelledProgram CallReader ArrowReader ArrowMachine
  BottomWorld BottomView PrefixMatchBridge.
From Joint Require DLeafSimple DLeafMachine BottomRawInfer.
From Relay Require GraphResult.
From Least Require Domain DomainRun Compute.
From Weave Require Pair PairCert Frame FrameCost FrameShift Prefix Dispatch Run.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.
Local Abbreviation derives := (Arrows.typed (DLeafSimple.compatible bit)).

Definition need G a b t r p xs :=
  Nat.max (Prefix.ticks b r+3) (Compute.need G (FrameCost.term a t p xs)).

Section Rows.
Variables (G:list tree) (a b d:tree) (t r p:tm tree) (xs:list (tm tree)).
Hypotheses (fn:derives [a] t b) (outer:derives [b] r d) (arg:derives G p a)
  (all:Frame.closed xs) (eq:Compute.output [b] r=body (Frame.frame xs)).
Local Abbreviation u:=(FrameCost.term a t p xs).
Local Abbreviation n:=(need G a b t r p xs).
Local Abbreviation y:=(Compute.output G u).
Let frame:=@FrameShift.frame_type b d r xs outer all eq.
Let ty:=@Frame.checked G a b d t p xs fn frame arg all.

Lemma pg : program (ctx G) (body u).
Proof.
  exists (length G),bottom,u. exact (conj (@GraphResult.bindings G)
    (conj (DLeafMachine.scope ty) eq_refl)).
Qed.

Theorem method live ps mode f : Dispatch.installed a b d t r live ->
  whnf_method (checker_mode mode f live ps) (ctx G) (Pair.query p)=
    if n<=?f then Accept y else Decline OutOfFuel.
Proof.
  intro hit. rewrite (@Run.method a b d t r live ps (ctx G) p xs hit outer all eq pg mode f [] []),
    (@FrameCost.curve G a b d t p xs fn frame arg all [] [] f).
  unfold need. destruct (Nat.leb_spec (Prefix.ticks b r+3) f),
    (Nat.leb_spec (Compute.need G u) f),(Nat.leb_spec (Nat.max (Prefix.ticks b r+3) (Compute.need G u)) f);try lia;reflexivity.
Qed.

Theorem public live ps f : Dispatch.installed a b d t r live ->
  whnf f live ps (ctx G) (Pair.query p)=if n<=?f then Accept y else Decline OutOfFuel.
Proof.
  intro hit. rewrite <-(@method live ps NormalReduction f hit).
  rewrite (@Run.public a b d t r live ps (ctx G) p xs hit outer all eq pg f [] []).
  exact (eq_sym (@Run.method a b d t r live ps (ctx G) p xs hit outer all eq pg NormalReduction f [] [])).
Qed.

Lemma floor : 2<=Compute.need G u.
Proof.
  pose proof (@Compute.exact G u d ty [] [] _ 1 (@GraphResult.bindings G)) as small.
  rewrite (@public_core [] [] _ _ _ pg (BottomRawInfer.support _ _)) in small.
  destruct (Nat.leb_spec (Compute.need G u) 1);[|lia].
  unfold FrameCost.term in small. rewrite <-Frame.applied in small.
  change (core 1 [] [] (ctx G) (core_apps (Domain.value a t) (body p::map body xs))=Accept y) in small.
  unfold Domain.value in small. rewrite apply_batch in small. discriminate.
Qed.

Theorem savings :
  Compute.need G (PairCert.inline a b t r p)=n+Nat.min (S (Prefix.ticks b r)) (Compute.need G u-2) /\
  Compute.output G (PairCert.inline a b t r p)=y.
Proof.
  destruct (@FrameShift.pair G a b d t r p xs fn outer arg all eq) as [cost same].
  split;[rewrite cost;unfold need;pose proof floor;lia|exact same].
Qed.

Theorem preserves tr E : certified (Pair.rows a b d t r) tr E ->
  forall ps f z,whnf f (Pair.rows a b d t r) ps (ctx G) (Pair.query p)=Accept z ->
    exists v,z=body v /\ read ps (length G) z=Some (labelled B v) /\
      derives G v d /\ VIsDefEq E 0 (telescope G) (PairCert.invoke (labelled B p)) (labelled B v) (A d) /\
      forall pat,VWHNF E 0 pat (telescope G) (labelled B v).
Proof.
  intros state ps f z ok.
  rewrite (@Run.public a b d t r _ ps (ctx G) p xs (Pair.installed a b d t r)
    outer all eq pg f [] ps) in ok.
  destruct (_<=?_) in ok;[|discriminate].
  exact (@FrameCost.preserves a b d t r tr E state G p xs arg all eq [] ps f z ok).
Qed.
End Rows.

Print Assumptions pg.
Print Assumptions method.
Print Assumptions public.
Print Assumptions floor.
Print Assumptions savings.
Print Assumptions preserves.
