(** In a Direct-only executable stream every successful call on a
    readable source with assumption slots yields a plan. There is no
    trace, passivity gate or typing premise in this inversion. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax EagerPolicy WhnfPolicy Checker SemanticModel
  DeclarativeTyping TypingLemmas PatternConfluence EnvDeclTheory Inductive.
From Joint Require Import Singleton ExecutableIota CallReader ArrowReader ArrowMachine
  PrefixMatch PrefixMatchBridge PrefixMatchStream RunHeadDelta RunHeadMachine
  RunHeadReflect TypedIotaBridge NestedCore NestedPlan PrefixMatchInst NestedStuck FamilyStream NestedLoop NestedActive.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

From Joint Require Reopen.

Definition only ds := forall n c, find_decl n ds = Some c ->
  inactive c \/ n = rec_name owner.

Lemma at_head ds ps g k n us x xs :
  core (S (S k)) ds ps g (core_apps (EConst n us) (x::xs)) =
  (ignored <- get_constant ds ps n us ;;
   q <- core_reduce_quotient (checker (S k) ds ps) ds g (core_apps (EConst n us) (x::xs)) ;;
   v <- match q with Some a => Accept (Some a)
        | None => core_reduce_recursor (checker (S k) ds ps) (S k) ds g
                    (core_apps (EConst n us) (x::xs)) end ;;
   match v with Some z => core (S k) ds ps g z
   | None => Accept (core_apps (EConst n us) (x::xs)) end).
Proof.
  destruct (app_shape (EConst n us) x xs) as (fn & a & eq).
  change (core_apps (EConst n us) (x::xs) = EApp fn a) in eq.
  rewrite expand_core,eq. unfold whnf_core_step. rewrite <-eq,spine_apps,app_nil_r.
  cbn [core_spine]. change (whnf_core_method (checker (S k) ds ps) false g (EConst n us))
    with (bind (get_constant ds ps n us) (fun _ => Accept (EConst n us))).
  destruct (get_constant _ _ _ _);reflexivity.
Qed.

Lemma short ds ps g a x xs :
  core 1 ds ps g (core_apps a (x::xs)) = Decline OutOfFuel.
Proof.
  destruct (app_shape a x xs) as (fn & b & eq).
  change (core_apps a (x::xs) = EApp fn b) in eq. rewrite eq,expand_core.
  unfold whnf_core_step. destruct (core_spine _ _);reflexivity.
Qed.

Lemma inert ds ps g n us x xs c : get_constant ds ps n us = Accept c ->
  (inactive c \/ (c = recAt Direct true /\ length xs <= 2)) ->
  profile ds ps g (core_apps (EConst n us) (x::xs)) (core_apps (EConst n us) (x::xs)) 1.
Proof.
  intros found weak [|k];[apply short|]. rewrite at_head,found. cbn [bind].
  apply get_iff in found as [find _].
  unfold core_reduce_quotient, core_reduce_recursor.
  rewrite spine_apps,app_nil_r. cbn [core_spine]. rewrite find.
  destruct weak as [p|[-> len]].
  - unfold inactive in p. destruct (decl_kind_of c);try contradiction;reflexivity.
  - destruct xs as [|a [|b [|m rest]]];try reflexivity;cbn in len;lia.
Qed.

Section Inversion.
Context {ds:environment} {ps:list name} {g:Syntax.context}
  {tr:list VDecl} {E:VEnv} {d:nat} (formed:chunks ds)
  (state:certified ds tr E) (hit:entries ds Direct)
  (plain:core_structure ds owner = false).
Context (alone:only ds) (local:slots g d).
Local Abbreviation result := (@prefix ds ps g E d).
Local Abbreviation goal := (@reflect ds ps g E d).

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
  assert (terminal : inactive c \/ (c = recAt Direct true /\ length xs <= 2) ->
    result (core_apps (EConst n us) (x::xs)) h).
  { intro p. pose proof (@inert ds ps g n us x xs c get p) as cost.
    rewrite cost in run. injection run as <-. apply (identity (j:=1)).
    - unfold settled. rewrite spine_apps. exact I.
    - unfold checked. rewrite spine_apps. now exists c.
    - exact cost. }
  apply get_iff in get as [find [_ [len levels]]].
  destruct (alone find) as [p| ->]; [now apply terminal;left|].
  rewrite (proj1 hit) in find. injection find as <-.
  destruct xs as [|m [|i [|t rest]]];try solve [apply terminal;right;split;[reflexivity|cbn;lia]].
  destruct us as [|u [|v us]];try discriminate.
  exact (@active ds ps g tr E d formed state hit plain u levels x m i t rest k X h ih rd run).
Qed.
Lemma sorts l x xs : check_level ps l = Accept tt ->
  profile ds ps g (core_apps (ESort l) (x::xs)) (core_apps (ESort l) (x::xs)) 1.
Proof.
  intros p [|k];[apply short|].
  destruct (app_shape (ESort l) x xs) as (fn & a & eq).
  change (core_apps (ESort l) (x::xs) = EApp fn a) in eq.
  rewrite expand_core,eq. unfold whnf_core_step. rewrite <-eq,spine_apps,app_nil_r. cbn [core_spine].
  change (whnf_core_method (checker (S k) ds ps) false g (ESort l))
    with (bind (check_level ps l) (fun _ => Accept (ESort l))).
  rewrite p. cbn [bind core_spine]. unfold core_reduce_quotient,core_reduce_recursor.
  now rewrite spine_apps.
Qed.

Lemma products n bi A b x xs :
  profile ds ps g (core_apps (EPi n bi A b) (x::xs)) (core_apps (EPi n bi A b) (x::xs)) 1.
Proof.
  intros [|k];[apply short|].
  destruct (app_shape (EPi n bi A b) x xs) as (fn & a & eq).
  change (core_apps (EPi n bi A b) (x::xs) = EApp fn a) in eq.
  rewrite expand_core,eq. unfold whnf_core_step. rewrite <-eq,spine_apps,app_nil_r. cbn [core_spine].
  change (whnf_core_method (checker (S k) ds ps) false g (EPi n bi A b))
    with (Accept (EPi n bi A b)).
  cbn [bind core_spine]. unfold core_reduce_quotient,core_reduce_recursor.
  now rewrite spine_apps.
Qed.

Lemma apply_sort l x xs k y :
  core (S (S k)) ds ps g (core_apps (ESort l) (x::xs)) = Accept y ->
  check_level ps l = Accept tt.
Proof.
  destruct (app_shape (ESort l) x xs) as (fn & a & eq).
  change (core_apps (ESort l) (x::xs) = EApp fn a) in eq.
  rewrite expand_core,eq. unfold whnf_core_step. rewrite <-eq,spine_apps,app_nil_r. cbn [core_spine].
  change (whnf_core_method (checker (S k) ds ps) false g (ESort l))
    with (bind (check_level ps l) (fun _ => Accept (ESort l))).
  destruct (check_level ps l) as [[]| |];intro;try discriminate;reflexivity.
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
      * unfold checked. rewrite spine_apps. exact I.
      * intros [|f];rewrite (core_neutral ds ps x xs _ slot);reflexivity.
    + pose proof (@sorts l x xs (@apply_sort l x xs k y run)) as cost.
      rewrite cost in run. injection run as <-. apply (identity (j:=1));[unfold settled|unfold checked|exact cost];rewrite spine_apps;exact I.
    + exact (@applied n l x xs k X y ih rd run).
    + rewrite apply_batch in run.
      pose proof (@beta_eq ds ps tr E d state n b h1 h2 x xs) as path.
      destruct (path X rd) as [Z [rz _]].
      destruct (ih k (le_n _) _ _ _ rz run) as [a c f eq plug].
      constructor;[assumption|assumption|assumption|exact (compose path eq)|].
      intros z bill next. destruct (plug _ _ next) as [b' tail].
      exists (beta b'). exact (@NestedPlan.batch ds ps g n b h1 h2 x xs z b' tail).
    + pose proof (products n b h1 h2 x xs) as cost.
      rewrite cost in run. injection run as <-. apply (identity (j:=1));[unfold settled|unfold checked|exact cost];rewrite spine_apps;exact I.
Qed.
End Inversion.

Print Assumptions at_head.
Print Assumptions short.
Print Assumptions inert.
Print Assumptions applied.
Print Assumptions sorts.
Print Assumptions products.
Print Assumptions apply_sort.
Print Assumptions cores.
