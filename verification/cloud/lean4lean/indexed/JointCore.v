(** Full core inversion for active completion. Use the prior
    classification to distinguish underapplication from a reached
    call, then descend on the actual checker depth. *)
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
From Joint Require Import JointLoop.

Section Inversion.
Context {ds:environment} {ps:list name} {g:Syntax.context}
  {tr:list VDecl} {E:VEnv} {d:nat} (formed:chunks ds)
  (state:certified ds tr E).
Context (subset:allowed ds) (local:slots g d).
Local Abbreviation result := (@stage ds ps d).
Local Abbreviation goal := (@reflects ds ps g d).

Lemma applied n us x xs k X h :
  (forall j, j < S k -> goal j) ->
  read ps d (core_apps (EConst n us) (x::xs)) = Some X ->
  core (S (S k)) ds ps g (core_apps (EConst n us) (x::xs)) = Accept h ->
  result (core_apps (EConst n us) (x::xs)) h.
Proof.
  intros ih rd run.
  assert (got : exists c, get_constant ds ps n us = Accept c).
  { rewrite at_head in run. destruct (get_constant _ _ _ _);try discriminate;eauto. }
  destruct got as [c get].
  assert (terminal : inactive c \/ (c = Singleton.recAt Direct true /\ length xs <= 2) \/
   (c = small /\ length xs <= 3) ->
    result (core_apps (EConst n us) (x::xs)) h).
  { intro p. pose proof (@idle ds ps g n us x xs c get p) as cost.
    rewrite cost in run. injection run as <-. apply (@under ds ps d n us c (x::xs) get).
    cbn [length]. destruct p as [p|[[p q]|[p q]]];[now left|right;left|right;right];split;auto;lia. }

  apply get_iff in get as [find [_ [len levels]]].
  destruct (classify formed state subset find) as [p|[[-> [hit plain]]|[-> hit]]].
  - now apply terminal;left.
  - rewrite (proj1 hit) in find. injection find as <-.
    destruct xs as [|m [|i [|t rest]]];try solve [apply terminal;right;left;split;[reflexivity|cbn;lia]].
    destruct us as [|u [|v us]];try discriminate.
    exact (@single_case ds ps g tr E d formed state subset local u levels x m i t rest k X h hit plain ih rd run).
  - rewrite (rec_present hit) in find. injection find as <-.
    destruct xs as [|l [|r [|i [|t rest]]]];try solve [apply terminal;right;right;split;[reflexivity|cbn;lia]].
    destruct us as [|u [|v us]];try discriminate.
    exact (@dual_case ds ps g tr E d formed state subset local u levels x l r i t rest k X h hit ih rd run).
Qed.

Theorem cores k : goal k.
Proof.
  induction k as [k ih] using lt_wf_ind.
  intros e X y rd run. pose proof (@readable_head ps d e X rd []) as heads.
  destruct (core_spine e []) as [h args] eqn:shape.
  pose proof (Reopen.spine_rebuild shape) as eq. change (core_apps h args = e) in eq.
  destruct args as [|x xs].
  - change (h = e) in eq. subst e. destruct h; try contradiction.
    + destruct (@local n heads) as [A slot]. rewrite (core_var ds ps k slot) in run.
      injection run as <-. exact (@flat ds ps d (EBVar n) [] I).
    + rewrite expand_core in run. unfold whnf_core_step in run.
      destruct (check_level ps l) as [[]| |] eqn:ok; try discriminate.
      injection run as <-. exact (@flat ds ps d (ESort l) [] I).
    + rewrite expand_core in run. unfold whnf_core_step in run.
      destruct (get_constant ds ps n l) as [c| |] eqn:ok; try discriminate.
      injection run as <-. apply (@under ds ps d n l c [] ok).
      apply get_iff in ok as [find _].
      destruct (classify formed state subset find) as [p|[[-> [hit plain]]|[-> hit]]].
      * now left.
      * rewrite (proj1 hit) in find. injection find as <-. right;left. split;[reflexivity|cbn;lia].
      * rewrite (rec_present hit) in find. injection find as <-. right;right. split;[reflexivity|cbn;lia].
    + injection run as <-. apply lambda.
    + injection run as <-. exact (@flat ds ps d (EPi n b h1 h2) [] I).
  - subst e. destruct k as [|k];[rewrite short in run;discriminate|].
    destruct h;try contradiction.
    + destruct (@local n heads) as [A slot]. rewrite (core_neutral ds ps x xs (S k) slot) in run.
      injection run as <-. exact (@flat ds ps d (EBVar n) (x::xs) I).
    + pose proof (@sorts ds ps g l x xs (@apply_sort ds ps g l x xs k y run)) as cost.
      rewrite cost in run. injection run as <-. exact (@flat ds ps d (ESort l) (x::xs) I).
    + exact (@applied n l x xs k X y ih rd run).
    + rewrite apply_batch in run.
      pose proof (@JointRoute.batch ds ps d n b h1 h2 x xs) as p.
      destruct (p X rd) as [Z [rz _]].
      exact (through p (ih k (le_n _) _ Z y rz run)).
    + pose proof (@products ds ps g n b h1 h2 x xs) as cost.
      rewrite cost in run. injection run as <-. exact (@flat ds ps d (EPi n b h1 h2) (x::xs) I).
Qed.
End Inversion.

Print Assumptions applied.
Print Assumptions cores.
