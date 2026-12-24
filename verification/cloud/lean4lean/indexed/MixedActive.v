(** The same recursive-call argument applies to both eliminators.
    No comparisons, inferred types or matching levels are required. *)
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
From Joint Require Import TwinCore.

Lemma major_read ps d f t xs X :
  read ps d (core_apps (EApp f t) xs) = Some X -> exists T, read ps d t = Some T.
Proof.
  intro rd. destruct (@read_prefix ps d xs _ _ rd) as [Z r].
  cbn [read] in r. destruct (read ps d t);[eauto|]. destruct (read ps d f);discriminate.
Qed.

Section Mixed.
Context {ds:environment} {ps:list name} {g:Syntax.context}
  {tr:list VDecl} {E:VEnv} {d:nat} (formed:chunks ds)
  (state:certified ds tr E) {u:level} (ok:check_levels ps [u] = Accept tt).

Lemma direct M m i t xs k X h : entries ds Direct -> core_structure ds owner = false ->
  (forall j, j < S k -> @reflects ds ps g E d j) ->
  read ps d (core_apps (redex u M m i t) xs) = Some X ->
  core (S (S k)) ds ps g (core_apps (redex u M m i t) xs) = Accept h ->
  @stage ds ps g E d (core_apps (redex u M m i t) xs) h.
Proof.
  intros hit plain ih rd run.
  refine (@active ds ps g tr E d formed state _ t
    (fun z => option_map (fun P => core_apps (EApp m P) xs) (field_at z))
    k X h ih rd run _ _ (major_read rd) (@low ds ps g u M m i t xs)
    (@demands ds ps g hit u ok M m i t xs k h run) _ _).
  - unfold settled. rewrite spine_apps. exact I.
  - unfold NestedStuck.checked. rewrite spine_apps.
    exists (Singleton.recAt Direct true). exact (@rec_get ds Direct ps u hit ok).
  - intros j no. rewrite (dispatch_step hit ok),(@short_major ds g hit u M m i t xs _ _ no).
    reflexivity.
  - intros z Y rz good path. unfold follow. destruct (field_at z) as [P|] eqn:ctor.
    + pose proof (field_shape hit good ctor) as id. subst z. split.
      * intros j run'. exact (@residual ds ps g hit u ok M m i t xs j P run').
      * intros w. injection 1 as <-. exact (@FamilyStream.tail ds tr E ps formed state hit d u M m i t P xs path).
    + split;[|discriminate]. intros j maj. rewrite (dispatch_step hit ok).
      now rewrite (@no_rule ds ps g hit plain u M m i t xs _ _ z d Y maj rz ctor).
Qed.

Lemma dual M l r i t xs k X h : both ds ->
  (forall j, j < S k -> @reflects ds ps g E d j) ->
  read ps d (core_apps (call u M l r i t) xs) = Some X ->
  core (S (S k)) ds ps g (core_apps (call u M l r i t) xs) = Accept h ->
  @stage ds ps g E d (core_apps (call u M l r i t) xs) h.
Proof.
  intros hit ih rd accept.
  refine (@active ds ps g tr E d formed state _ t (pick l r xs) k X h ih rd accept
    _ _ (major_read rd) (@short ds ps g (EConst nameF [u]) M (l::r::i::t::xs)) _ _ _).
  - unfold settled. rewrite spine_apps. exact I.
  - unfold NestedStuck.checked. rewrite spine_apps. exists small.
    change (get_constant ds ps nameF [u] = Accept small).
    unfold get_constant. rewrite (rec_present hit). cbn [small recAt recursor decl_params
      decl_kind_of require length Nat.eqb bind]. now rewrite ok.
  - rewrite (TwinCore.run hit ok) in accept. unfold core_to_constructor in accept.
    destruct (whnf_method _ _ _) as [a| |];[now exists a|discriminate|discriminate].
  - intros j no. rewrite (TwinCore.run hit ok). unfold core_to_constructor. now rewrite no.
  - intros z Y rz good path. split.
    + intros j h'. rewrite (TwinCore.run hit ok).
      assert (keep : core_to_constructor (checker (S j) ds ps) (S j) ds g nameB false t = Accept z).
      { unfold core_to_constructor. rewrite h'. cbn [bind].
        destruct z;try discriminate rz;try (rewrite (ordinary hit); reflexivity).
        all: destruct (fst (core_spine _ _));try (rewrite (ordinary hit);reflexivity);
          destruct (core_constructor _ _);[reflexivity|now rewrite (ordinary hit)]. }
      rewrite keep. cbn [bind]. unfold follow,pick. destruct (tag_of z) as [b|];
        [exact (@arm ds ps g u M l r i t xs j b)|reflexivity].
    + unfold pick. destruct (tag_of z) as [b|] eqn:tag;[|discriminate].
      destruct (leaf_shape hit good tag) as [w ->]. intros y. injection 1 as <-.
      exact (@TwinStep.tail ds tr E ps formed state (rec_present hit) d u M l r i t b w xs path).
Qed.
End Mixed.

Print Assumptions major_read.
Print Assumptions direct.
Print Assumptions dual.
