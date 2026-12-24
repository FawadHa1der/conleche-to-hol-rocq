(** Invert any successful core call in the mixed fragment. The
    variable, lambda and product cases follow NestedReflect.cores. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax EagerPolicy WhnfPolicy Checker SemanticModel
  DeclarativeTyping TypingLemmas PatternConfluence EnvDeclTheory Inductive.
From Joint Require Import Singleton ExecutableIota CallReader ArrowReader ArrowMachine
  PrefixMatch PrefixMatchBridge PrefixMatchStream RunHeadDelta RunHeadMachine
  RunHeadReflect TypedIotaBridge NestedCore NestedPlan PrefixMatchInst NestedStuck
  FamilyStream NestedLoop NestedActive NestedReflect.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import MixedLoop LimitDecl LimitGate TwinTyped TwinStep.
From Joint Require Reopen.
From Joint Require Import TwinCore MixedLookup MixedActive.

Lemma idle ds ps g n us x xs c : get_constant ds ps n us = Accept c ->
  (inactive c \/ (c = Singleton.recAt Direct true /\ length xs <= 2) \/
   (c = small /\ length xs <= 3)) ->
  profile ds ps g (core_apps (EConst n us) (x::xs)) (core_apps (EConst n us) (x::xs)) 1.
Proof.
  intros found weak [|k];[apply short|]. rewrite at_head,found. cbn [bind].
  apply get_iff in found as [find _].
  unfold core_reduce_quotient, core_reduce_recursor.
  rewrite spine_apps,app_nil_r. cbn [core_spine]. rewrite find.
  destruct weak as [p|[[-> len]|[-> len]]].
  - unfold inactive in p. destruct (decl_kind_of c);try contradiction;reflexivity.
  - destruct xs as [|a [|b [|m rest]]];try reflexivity;cbn in len;lia.
  - destruct xs as [|a [|b [|i [|t rest]]]];try reflexivity;cbn in len;lia.
Qed.

Section Inversion.
Context {ds:environment} {ps:list name} {g:Syntax.context}
  {tr:list VDecl} {E:VEnv} {d:nat} (formed:chunks ds)
  (state:certified ds tr E).
Context (subset:allowed ds) (local:slots g d).
Local Abbreviation result := (@stage ds ps g E d).
Local Abbreviation goal := (@reflects ds ps g E d).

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
    rewrite cost in run. injection run as <-. apply (identity (j:=1)).
    - unfold settled. rewrite spine_apps. exact I.
    - unfold NestedStuck.checked. rewrite spine_apps. now exists c.
    - exact cost. }
  apply get_iff in get as [find [_ [len levels]]].
  destruct (classify formed state subset find) as [p|[[-> [hit plain]]|[-> hit]]].
  - now apply terminal;left.
  - rewrite (proj1 hit) in find. injection find as <-.
    destruct xs as [|m [|i [|t rest]]];try solve [apply terminal;right;left;split;[reflexivity|cbn;lia]].
    destruct us as [|u [|v us]];try discriminate.
    exact (@direct ds ps g tr E d formed state u levels x m i t rest k X h hit plain ih rd run).
  - rewrite (rec_present hit) in find. injection find as <-.
    destruct xs as [|l [|r [|i [|t rest]]]];try solve [apply terminal;right;right;split;[reflexivity|cbn;lia]].
    destruct us as [|u [|v us]];try discriminate.
    exact (@MixedActive.dual ds ps g tr E d formed state u levels x l r i t rest k X h hit ih rd run).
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
      injection run as <-. apply (identity (j:=0));[exact I|exact I|].
      intro f. exact (core_var ds ps f slot).
    + rewrite expand_core in run. unfold whnf_core_step in run.
      destruct (check_level ps l) as [[]| |] eqn:ok; try discriminate.
      injection run as <-. apply (identity (j:=0));[exact I|exact I|].
      intro f. rewrite expand_core. unfold whnf_core_step. now rewrite ok.
    + rewrite expand_core in run. unfold whnf_core_step in run.
      destruct (get_constant ds ps n l) as [c| |] eqn:ok; try discriminate.
      injection run as <-. apply (identity (j:=0));[exact I|now exists c|].
      intro f. rewrite expand_core. unfold whnf_core_step. now rewrite ok.
    + injection run as <-. apply (identity (j:=0));[exact I|exact I|intro;reflexivity].
    + injection run as <-. apply (identity (j:=0));[exact I|exact I|intro;reflexivity].
  - subst e. destruct k as [|k];[rewrite short in run;discriminate|].
    destruct h;try contradiction.
    + destruct (@local n heads) as [A slot]. rewrite (core_neutral ds ps x xs (S k) slot) in run.
      injection run as <-. apply (identity (j:=1)).
      * unfold settled. rewrite spine_apps. exact I.
      * unfold NestedStuck.checked. rewrite spine_apps. exact I.
      * intros [|f];rewrite (core_neutral ds ps x xs _ slot);reflexivity.
    + pose proof (@sorts ds ps g l x xs (@apply_sort ds ps g l x xs k y run)) as cost.
      rewrite cost in run. injection run as <-. apply (identity (j:=1));[unfold settled|unfold NestedStuck.checked|exact cost];rewrite spine_apps;exact I.
    + exact (@applied n l x xs k X y ih rd run).
    + rewrite apply_batch in run.
      pose proof (@beta_eq ds ps tr E d state n b h1 h2 x xs) as path.
      destruct (path X rd) as [Z [rz _]].
      destruct (ih k (le_n _) _ _ _ rz run) as [a c eq [j cost]].
      constructor;[assumption|assumption|exact (compose path eq)|].
      exists (S j). intros [|f];rewrite apply_batch;[reflexivity|exact (cost f)].
    + pose proof (@products ds ps g n b h1 h2 x xs) as cost.
      rewrite cost in run. injection run as <-. apply (identity (j:=1));[unfold settled|unfold NestedStuck.checked|exact cost];rewrite spine_apps;exact I.
Qed.
End Inversion.

Print Assumptions idle.
Print Assumptions applied.
Print Assumptions cores.
