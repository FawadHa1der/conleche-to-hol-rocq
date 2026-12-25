(** Closed operands may be recovered dynamically after any number
    of beta batches in the outer declaration. The remaining budget
    for the local computation is the full depth, not a difference. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations EagerPolicy WhnfPolicy SemanticModel
  PatternConfluence EnvDeclTheory.
From Joint Require Import Arrows WeakHead LabelledProgram ArrowReader ArrowMachine BottomWorld BottomView
  PrefixMatchAlias SeedTower.
From Joint Require PolicyLocal DLeafMachine DLeafSimple BottomRawInfer ComposeImage.
From Front Require Import HeadStep HeadScan.
From Front Require HeadExact.
From Live Require Twins.
From Zeta Require LetCases.
From Relay Require GraphResult.
From Least Require DomainRun Route Compute.
From Weave Require Pair PairCert Prefix Dispatch Frame FrameCost FrameShift.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.
Local Abbreviation derives := (Arrows.typed (DLeafSimple.compatible bit)).

Lemma decision a t k f p xs : Frame.closed xs ->
  Dispatch.decision a t k (body (Frame.frame xs)) f (body p)=
  if k+2<=?f then Accept (WhnfContinue (body (FrameCost.term a t p xs))) else Decline OutOfFuel.
Proof.
  intro all. unfold Frame.frame. rewrite Frame.emit.
  change (body (var 0)) with (EBVar 0). rewrite Dispatch.neutral.
  set (x:=call Twins.z (body p)).
  assert (same:map (Syntax.subst 0 x) (map body xs)=map body xs).
  { induction all as [|y ys sy _ ih];[reflexivity|].
    cbn [map]. now rewrite (@PolicyLocal.closed y 0 x sy),ih. }
  unfold Dispatch.next. now rewrite same,Frame.applied.
Qed.

Section Closed.
Variables (a b d:tree) (t r:tm tree) (live:environment) (ps:list name) (g:context)
  (p:tm tree) (xs:list (tm tree)).
Hypotheses (hit:Dispatch.installed a b d t r live) (outer:derives [b] r d)
  (all:Frame.closed xs) (eq:Compute.output [b] r=body (Frame.frame xs)).
Local Abbreviation e:=(body (FrameCost.term a t p xs)).
Hypothesis pg:program g e.

Theorem method mode f target qs :
  whnf_method (checker_mode mode f live ps) g (Pair.query p)=
    if Prefix.ticks b r+3<=?f then whnf f target qs g e else Decline OutOfFuel.
Proof.
  unfold Pair.query. rewrite (@Dispatch.method a b d t r live mode ps g hit f _ outer).
  unfold Prefix.result. rewrite eq.
  destruct (LetCases.enough mode) as [m lim]. rewrite lim.
  unfold Dispatch.dispatch. rewrite decision by assumption.
  destruct (Nat.leb_spec 2 f), (Nat.leb_spec (Prefix.ticks b r+3) f);try lia;[| |reflexivity];
    destruct (Nat.leb_spec (Prefix.ticks b r+2) (Nat.pred f));try lia;[|reflexivity].
  destruct f as [|f];[lia|]. cbn [bind Nat.pred].
  rewrite <-(@Route.local live ps g _ (S f) target qs pg (BottomRawInfer.support _ _)).
  exact (@ComposeImage.local mode live ps g Twins.a _ m f false pg).
Qed.

Theorem public f target qs :
  whnf f live ps g (Pair.query p)=
    if Prefix.ticks b r+3<=?f then whnf f target qs g e else Decline OutOfFuel.
Proof.
  rewrite <-(method NormalReduction f target qs).
  destruct f as [|f];[reflexivity|].
  change (Pair.query p) with (wrap [Twins.c;Twins.z] (body p)).
  unfold whnf,checker. now rewrite HeadExact.supported,BottomRawInfer.support.
Qed.
End Closed.

Lemma eventual env ps g e y n : program g e -> core_supported env e=true ->
  ((exists f,whnf f env ps g e=Accept y) <-> (exists f,n<=f /\ whnf f env ps g e=Accept y)).
Proof.
  intros pg sup. split;[|intros (f&_&yes);now exists f].
  rewrite public_result by assumption. intros [path norm].
  destruct (count_path path) as [k steps]. exists (n+k+2). split;[lia|].
  rewrite public_core by assumption. eapply core_complete;[exact pg|exact steps|exact norm|lia].
Qed.

Theorem halts a b d t r live ps g p xs :
  Dispatch.installed a b d t r live -> derives [b] r d -> Frame.closed xs ->
  Compute.output [b] r=body (Frame.frame xs) -> Arrows.scoped 1 t -> Arrows.scoped 0 p ->
  ((exists f y,whnf f live ps g (Pair.query p)=Accept y) <->
    wh_halts (Arrows.sub 0 (forget p) (forget (Frame.feed t xs)))).
Proof.
  intros hit ty all eq st sp.
  assert (pg:program g (body (FrameCost.term a t p xs))).
  { exists 0,bottom,(FrameCost.term a t p xs). split;[intros i lt;lia|].
    exact (conj (@Frame.scope 0 (DomainRun.applied a t p) xs (conj st sp) all) eq_refl). }
  rewrite <-(@Frame.halts a t p xs [] [] g st sp all).
  pose proof (@public a b d t r live ps g p xs hit ty all eq pg) as law.
  split;intros (f&y&run).
  - rewrite (law f [] []) in run. destruct (_<=?_) in run;[now exists f,y|discriminate].
  - destruct (proj1 (@eventual [] [] g _ y (Prefix.ticks b r+3) pg (BottomRawInfer.support _ _))
      (ex_intro _ f run)) as (h&le&yes). exists h,y. rewrite (law h [] []), (proj2 (Nat.leb_le _ _) le).
    exact yes.
Qed.

Print Assumptions decision.
Print Assumptions method.
Print Assumptions public.
Print Assumptions eventual.
Print Assumptions halts.
