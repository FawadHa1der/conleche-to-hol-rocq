(** The first two rounds of any admitted pair. The second step
    either returns a lambda or carries all pending operands into
    the expansion of z. No independence of the operands is assumed. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations EagerPolicy WhnfPolicy SemanticModel
  PatternConfluence EnvDeclTheory.
From Joint Require Import Arrows LabelledProgram ArrowReader ArrowMachine BottomWorld BottomView
  PrefixMatchAlias SeedTower.
From Joint Require PolicyCore Reopen DLeafMachine DLeafSimple BottomRawInfer.
From Front Require Import HeadStep HeadScan.
From Front Require HeadExact.
From Bridge Require Bare Chronology.
From Live Require Twins.
From Beta Require Batch.
From Least Require Domain Compute.
From Weave Require Pair PairCert Prefix Pending.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition installed a b d t r env :=
  find_decl Twins.z env=Some (entry exposed Twins.z [] (paint (arr a b)) (Domain.value a t)) /\
  find_decl Twins.c env=Some (entry exposed Twins.c [] (paint (arr b d)) (Domain.value b r)).

Lemma later a b d t r env h more out :
  installed a b d t r env -> check_declarations h env more=Accept out ->
  installed a b d t r out.
Proof.
  intros [z c] ok. split;[exact (proj1 (@Chronology.earlier h env more out ok _ _ z))|
    exact (proj1 (@Chronology.earlier h env more out ok _ _ c))].
Qed.

Definition first b r x := EApp (Domain.value b r) (call Twins.z x).
Definition args y x := map (Syntax.subst 0 (call Twins.z x)) (snd (core_spine y [])).
Definition next a t x ys:=core_apps (Domain.value a t) (x::ys).

Definition decision a t k y f x : result whnf_round :=
  match y with
  | ELam _ _ _ _=>if k+1<=?f then Accept (WhnfDone (instantiate y (call Twins.z x)))
                  else Decline OutOfFuel
  | _=>if k+2<=?f then Accept (WhnfContinue (next a t x (args y x)))
       else Decline OutOfFuel
  end.

Lemma neutral a t k f x ys :
  decision a t k (core_apps (EBVar 0) ys) f x=
  if k+2<=?f then Accept (WhnfContinue (next a t x (map (Syntax.subst 0 (call Twins.z x)) ys)))
  else Decline OutOfFuel.
Proof.
  unfold decision,args. rewrite Batch.spine,app_nil_r.
  destruct ys as [|u ys];[reflexivity|].
  destruct (Batch.nonempty (EBVar 0) u ys) as (l&r&->). reflexivity.
Qed.

Section Pair.
Variables (a b d:Arrows.tree) (t r:tm Arrows.tree) (env:environment)
  (mode:reduction_mode) (ps:list name) (g:context).
Hypothesis hit:installed a b d t r env.

Lemma outer f x : step mode env ps g (S f) (call Twins.c (call Twins.z x))=
  Accept (WhnfContinue (first b r x)).
Proof.
  exact (@Bare.single mode env ps g Twins.c Twins.c (paint (arr b d)) HintOpaque
    (Some (Domain.value b r)) (proj2 hit) f (call Twins.z x)).
Qed.

Lemma local k y f x : Prefix.trace k (body r) y ->
  whnf_core_step (checker_mode mode f env ps) f env ps false g (first b r x)=
  PolicyCore.local mode (f-k) env ps g (instantiate y (call Twins.z x)).
Proof.
  intro tr. unfold call. rewrite <-(@Prefix.plug mode env ps g (EConst Twins.z []) x k _ _ tr f).
  change (PolicyCore.local mode (S f) env ps g (core_apps (Domain.value b r) [call Twins.z x])=PolicyCore.local mode f env ps g (instantiate (body r) (call Twins.z x))).
  unfold Domain.value. rewrite PolicyCore.apply_batch.
  assert (eq:core_beta (ELam NameAnon BDefault (paint b) (body r)) [call Twins.z x]=
    instantiate_many (body r) [call Twins.z x]) by now destruct r.
  now rewrite eq,instantiate_many_single.
Qed.

Lemma through k y f x : Prefix.trace k (body r) y -> Arrows.scoped 1 r ->
  step mode env ps g f (first b r x)=decision a t k y f x.
Proof.
  intros tr sc. pose proof (@local k y f x tr) as run.
  assert (out: (exists n bi A v, y=ELam n bi A v) \/
               (exists ys,y=core_apps (EBVar 0) ys)).
  { destruct (Prefix.endp tr) as [lam|(i&ys&eq)];[now left|right].
    pose proof (Prefix.path tr) as path.
    destruct (proj1 (@raw_image bottom r _) path) as (v&steps&->).
    destruct (@shape bottom v 1 (label_scope_steps sc steps) []) as
      [(j&ws&lt&s)|(n&bi&A&b'&ws&s)];[|congruence].
    rewrite eq in s. injection s as -> _. assert (j=0) by lia. subst j.
    exists ys. symmetry. exact (Reopen.spine_rebuild eq). }
  destruct out as [(n&bi&A&v&->)|(ys&->)].
  - unfold step,whnf_round_step. rewrite run. cbn [decision].
    destruct (Nat.leb_spec (k+1) f);destruct (f-k) eqn:amt;try lia;reflexivity.
  - rewrite neutral. unfold instantiate in run. rewrite Batch.apps in run.
    set (zs:=map (Syntax.subst 0 (call Twins.z x)) ys) in *.
    change (whnf_core_step (checker_mode mode f env ps) f env ps false g (first b r x)=PolicyCore.local mode (f-k) env ps g
      (core_apps (EConst Twins.z []) (x::zs))) in run.
    destruct (Nat.leb_spec (k+2) f) as [le|lt].
    + destruct (f-k) as [|[|h]] eqn:amt;try lia.
      rewrite PolicyCore.expand_core,(@Pending.rebuilt mode env ps g Twins.z Twins.z
        (paint (arr a b)) HintOpaque (Domain.value a t) h x zs (proj1 hit)) in run.
      rewrite (@Pending.finish mode env ps g Twins.z Twins.z (paint (arr a b)) HintOpaque
        (Domain.value a t) f x zs _ (proj1 hit) run).
      rewrite Pending.clear by now destruct x. reflexivity.
    + unfold step,whnf_round_step. rewrite run. destruct (f-k) as [|[|h]] eqn:amt;try lia;[reflexivity|].
      destruct (Batch.nonempty (EConst Twins.z []) x zs) as (l&m&->).
      rewrite PolicyCore.expand_core. unfold whnf_core_step. destruct (core_spine (EApp l m) []);reflexivity.
Qed.

Definition dispatch m f k y x :=
  if (2<=?f) then
    match m with
    | S (S rest) =>
      round <- decision a t k y (Nat.pred f) x ;;
      match round with
      | WhnfDone z => Accept z
      | WhnfContinue z => run_whnf_rounds rest (step mode env ps g (Nat.pred f)) z
      end
    | _=>Decline OutOfFuel
    end
  else Decline OutOfFuel.

Theorem rounds m f k y x : Prefix.trace k (body r) y -> Arrows.scoped 1 r ->
  run_whnf_rounds m (step mode env ps g (Nat.pred f)) (call Twins.c (call Twins.z x))=
    dispatch m f k y x.
Proof.
  intros tr sc. destruct f as [|[|f]];[now destruct m|now destruct m|].
  destruct m as [|[|m]];[reflexivity| |];cbn [run_whnf_rounds Nat.pred];rewrite outer;[reflexivity|].
  cbn [bind].
  now rewrite (@through k y (S f) x tr sc).
Qed.

Theorem method f x : Arrows.typed (DLeafSimple.compatible bit) [b] r d ->
  whnf_method (checker_mode mode f env ps) g (call Twins.c (call Twins.z x))=
    dispatch (whnf_round_limit mode) f (Prefix.ticks b r) (Prefix.result b r) x.
Proof.
  intro ty. destruct f as [|f];[reflexivity|].
  exact (@rounds (whnf_round_limit mode) (S f) _ _ x (Prefix.typed ty) (DLeafMachine.scope ty)).
Qed.
End Pair.

Theorem public a b d t r env ps g f x :
  installed a b d t r env -> Arrows.typed (DLeafSimple.compatible bit) [b] r d ->
  whnf f env ps g (Pair.query x)=
    dispatch a t env NormalReduction ps g normal_whnf_rounds f (Prefix.ticks b r)
      (Prefix.result b r) (body x).
Proof.
  intros ok ty. rewrite <-(@method a b d t r env NormalReduction ps g ok f _ ty).
  destruct f as [|f];[reflexivity|].
  change (Pair.query x) with (wrap [Twins.c;Twins.z] (body x)).
  unfold whnf,checker. now rewrite HeadExact.supported,BottomRawInfer.support.
Qed.

Print Assumptions later.
Print Assumptions neutral.
Print Assumptions outer.
Print Assumptions local.
Print Assumptions through.
Print Assumptions rounds.
Print Assumptions method.
Print Assumptions public.
