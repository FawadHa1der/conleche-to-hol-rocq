(** Follow the evaluation that actually succeeded. We reuse cost
    reflection for shape information on the returned major. The path
    proof is independent of source typing and of a supplied trace. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping
  TypingLemmas StrongTyping PatternConfluence EnvDeclTheory Inductive.
From Joint Require Import Singleton ExecutableIota CallReader ArrowReader
  PrefixMatch PrefixMatchBridge PrefixMatchStream PrefixMatchInst PrefixMatchDelta
  RunHeadDelta RunHeadReflect TypedIotaBridge NestedCore NestedStuck
  LimitDecl LimitGate TwinTyped TwinStep TwinCore WrappedRunPattern.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import JointPatterns.
From Joint Require Import JointNormal.
From LeanPort Require Import EagerPolicy WhnfPolicy.
From Joint Require Import ArrowMachine RunHeadMachine NestedPlan NestedLoop
  NestedActive NestedReflect MixedLoop MixedLookup MixedActive MixedReflect
  JointRest JointSafety JointRoute JointStop JointIdle.
From Joint Require Reopen.

Section Runs.
Context {ds:environment} {ps:list name} {g:Syntax.context}
  {tr:list VDecl} {E:VEnv} {d:nat} (formed:chunks ds)
  (state:certified ds tr E) (subset:allowed ds) (local:slots g d).

Definition reflects k := forall e X h, read ps d e = Some X ->
  core (S k) ds ps g e = Accept h -> @stage ds ps d e h.

Lemma loop k : reflects k -> forall r e X y, read ps d e = Some X ->
  whnf_loop r (checker k ds ps) k ds ps g e = Accept y ->
  @sim ds ps d e y /\ @ready ds ps d y.
Proof.
  intro inner. induction r as [|r ih];intros e X y rd run; [discriminate|].
  unfold whnf_loop in run. cbn [run_whnf_rounds] in run.
  destruct (whnf_round_step _ _ _ _ _ _) as [reply| |] eqn:act;try discriminate.
  destruct (round_cases (no_nat formed) act) as (h & c & hook & fin).
  destruct (inner e X h rd c) as [p complete].
  destruct reply as [z|z].
  - injection run as ->. destruct fin as [-> finish]. exact (conj p (complete finish)).
  - pose proof (link p (unfold_once formed state fin)) as steps.
    destruct (steps X rd) as [Z [rz _]].
    destruct (ih z Z y rz run) as [rest nf]. exact (conj (link steps rest) nf).
Qed.

Lemma major_run k t X z : reflects k -> read ps d t = Some X ->
  whnf_method (checker (S k) ds ps) g t = Accept z ->
  NestedStuck.checked ds ps z /\ @sim ds ps d t z /\ @ready ds ps d z.
Proof.
  intros ih rd run.
  split;[|exact (@loop k ih limit t X z rd run)].
  exact (proj1 (@MixedLoop.major_run ds ps g tr E d formed state k t X z
    (@MixedReflect.cores ds ps g tr E d formed state subset local k) rd run)).
Qed.

Lemma continue k e X h w :
  (forall j, j < S k -> reflects j) ->
  read ps d e = Some X -> @sim ds ps d e w -> core k ds ps g w = Accept h ->
  @stage ds ps d e h.
Proof.
  intros ih rd p run. destruct (p X rd) as [W [rw _]].
  destruct k;[discriminate|]. apply (through p). exact (ih k ltac:(lia) _ _ _ rw run).
Qed.

Context {u:level} (ok:check_levels ps [u] = Accept tt).

Lemma single_case M m i t xs k X h : entries ds Direct -> core_structure ds owner = false ->
  (forall j, j < S k -> reflects j) ->
  read ps d (core_apps (redex u M m i t) xs) = Some X ->
  core (S (S k)) ds ps g (core_apps (redex u M m i t) xs) = Accept h ->
  @stage ds ps d (core_apps (redex u M m i t) xs) h.
Proof.
  intros hit plain ih rd run.
  destruct (@demands ds ps g hit u ok M m i t xs k h run) as [z maj].
  destruct (major_read rd) as [T rt].
  destruct (@major_run k t T z (ih k (le_n _)) rt maj) as (good & p & nf).
  destruct (p T rt) as [Y [rz _]].
  destruct (field_at z) as [P|] eqn:ctor.
  - pose proof (field_shape hit good ctor) as id. subst z.
    rewrite (@residual ds ps g hit u ok M m i t xs k P maj) in run.
    exact (continue ih rd (@take_one ds ps d u M m i t P xs hit p) run).
  - rewrite (dispatch_step hit ok),(@no_rule ds ps g hit plain u M m i t xs _ _ z d Y maj rz ctor) in run.
    injection run as <-. exact (@miss_one ds ps d u M m i t xs z hit p nf ctor).
Qed.

Lemma dual_case M l r i t xs k X h : both ds ->
  (forall j, j < S k -> reflects j) ->
  read ps d (core_apps (TwinStep.call u M l r i t) xs) = Some X ->
  core (S (S k)) ds ps g (core_apps (TwinStep.call u M l r i t) xs) = Accept h ->
  @stage ds ps d (core_apps (TwinStep.call u M l r i t) xs) h.
Proof.
  intros hit ih rd run. rewrite (TwinCore.run hit ok) in run.
  assert (got : exists z, whnf_method (checker (S k) ds ps) g t = Accept z).
  { unfold core_to_constructor in run. destruct (whnf_method _ _ _) as [z| |];
      [now exists z|discriminate|discriminate]. }
  destruct got as [z maj]. destruct (major_read rd) as [T rt].
  destruct (@major_run k t T z (ih k (le_n _)) rt maj) as (good & p & nf).
  destruct (p T rt) as [Y [rz _]].
  assert (keep : core_to_constructor (checker (S k) ds ps) (S k) ds g nameB false t = Accept z).
  { unfold core_to_constructor. rewrite maj. cbn [Syntax.bind].
    destruct z;try discriminate rz;try (rewrite (ordinary hit); reflexivity).
    all: destruct (fst (core_spine _ _));try (rewrite (ordinary hit);reflexivity);
      destruct (core_constructor _ _);[reflexivity|now rewrite (ordinary hit)]. }
  rewrite keep in run. cbn [Syntax.bind] in run.
  destruct (tag_of z) as [b|] eqn:tag.
  - destruct (leaf_shape hit good tag) as [w ->].
    rewrite (@arm ds ps g u M l r i t xs k b) in run. exact (continue ih rd (@take_two ds ps d u M l r i t b w xs hit p) run).
  - injection run as <-. exact (@miss_two ds ps d u M l r i t xs z hit p nf tag).
Qed.
End Runs.

Print Assumptions loop.
Print Assumptions major_run.
Print Assumptions continue.
Print Assumptions single_case.
Print Assumptions dual_case.
