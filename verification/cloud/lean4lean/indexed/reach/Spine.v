(** Delta at the head of an arbitrary application. Peel conversions
    from the actual derivation of each application, then replay them
    after changing its function. No cancellation of products is needed. *)
From Stdlib Require Import List Arith.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping
  TypingLemmas StrongTyping PatternConfluence.
From Joint Require Import CallReader PrefixMatch StrengthClosed.
From FibreCheck Require Origin.
From Reach Require Unfold.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma deeper ps e : forall n k X, n <= k -> read ps n e = Some X ->
  read ps k e = Some X.
Proof.
  induction e; intros d k x le h; cbn [read] in *; try discriminate; try exact h.
  { destruct (Nat.ltb_spec n d) as [small|]; [|discriminate].
    now rewrite (proj2 (Nat.ltb_lt n k) (Nat.lt_le_trans _ _ _ small le)). }
  { destruct (read ps d e1) as [a|] eqn:p, (read ps d e2) as [b|] eqn:q;
      try discriminate. now rewrite (IHe1 d k _ le p), (IHe2 d k _ le q). }
  all: destruct (read ps d e1) as [a|] eqn:p, (read ps (S d) e2) as [z|] eqn:q;
    try discriminate;
    now rewrite (IHe1 d k _ le p), (IHe2 _ _ _ (le_n_S _ _ le) q).
Qed.

Lemma rebuild_spine e args h xs :
  core_spine e args = (h,xs) -> core_apps h xs = core_apps e args.
Proof.
  revert args. induction e; intros args p; try solve [injection p as <- <-; reflexivity].
  exact (IHe1 _ p).
Qed.

Lemma factor ds ps x y : core_unfold ds ps x = Accept (Some y) ->
  exists n us xs b, x = core_apps (EConst n us) xs /\ y = core_apps b xs /\
    core_unfold ds ps (EConst n us) = Accept (Some b).
Proof.
  unfold core_unfold. destruct (core_spine x []) as [h xs] eqn:shape.
  destruct h; try discriminate. cbn [core_spine].
  destruct (get_constant ds ps n l) as [d| |] eqn:get; try discriminate.
  cbn [Syntax.bind]. destruct (decl_kind_of d) eqn:kind; try discriminate;
    destruct (decl_value d) as [v|] eqn:val; try discriminate;
    injection 1 as <-; exists n,l,xs,(instantiate_levels (decl_params d) l v);
    split.
  all: try (symmetry; exact (rebuild_spine shape)).
  all: split; [reflexivity|cbn [core_spine]; rewrite get; cbn [Syntax.bind]; now rewrite kind,val].
Qed.

Section Lifting.
Context {E:VEnv} {U:nat} {G:list VExpr} (wf:VEnvWF E) (wg:VCtxWF E U G).

Lemma constant_path c ls T : VHasType E U G (VConst c ls) T ->
  exists ci, venv_constants E c = Some ci /\
    cast_path E U G (vinstL ls (vc_type ci)) T.
Proof.
  intro h. destruct (peel_cast wf wg (proj1 (VIsDefEqStrong_hasType'
    (VIsDefEq_strong wf wg h)))) as [S [core path]].
  inversion core; subst. eexists. split; eassumption.
Qed.

Lemma constant_cast c ls Y A T :
  VIsDefEq E U G (VConst c ls) Y A -> VHasType E U G (VConst c ls) T ->
  VIsDefEq E U G (VConst c ls) Y T.
Proof.
  intros eq h.
  destruct (constant_path (VIsDefEq_refl_l eq)) as (ci&l&p).
  destruct (constant_path h) as (ci'&l'&q). rewrite l in l'. injection l' as <-.
  exact (cast_apply q (cast_apply (cast_reverse p) eq)).
Qed.

Lemma application_cast f g a T :
  (forall B, VHasType E U G f B -> VIsDefEq E U G f g B) ->
  VHasType E U G (VApp f a) T -> VIsDefEq E U G (VApp f a) (VApp g a) T.
Proof.
  intros step h. destruct (peel_cast wf wg (proj1 (VIsDefEqStrong_hasType'
    (VIsDefEq_strong wf wg h)))) as [S [core path]].
  inversion core as [| | |G0 A B f0 a0 u v wu wv ha hb hp fn arg hr| | | |]; subst.
  exact (cast_apply path (VDF_appDF (step _ (VHasTypeStrong_hasType fn))
    (VHasTypeStrong_hasType arg))).
Qed.
End Lifting.

Section Spines.
Context {E:VEnv} {ps:list name} {n:nat}.

Definition preserves x y := forall X, read ps n x = Some X ->
  exists Y, read ps n y = Some Y /\
    forall G T, VEnvWF E -> VCtxWF E (length ps) G ->
      VHasType E (length ps) G X T -> VIsDefEq E (length ps) G X Y T.

Lemma arguments_preserve xs : forall x y, preserves x y ->
  preserves (core_apps x xs) (core_apps y xs).
Proof.
  induction xs as [|a xs ih]; intros x y step; [assumption|].
  apply ih. intros X rd. cbn [read] in rd.
  destruct (read ps n x) as [F|] eqn:r, (read ps n a) as [A|] eqn:v; try discriminate.
  injection rd as <-. destruct (step F r) as [H [s change_fn]].
  exists (VApp H A). split; [cbn [read]; now rewrite s,v|].
  intros G T wf wg. apply (application_cast wf wg).
  intros B h. exact (change_fn G B wf wg h).
Qed.

Theorem unfold_preserves ds x y :
  Origin.reachable ds -> rebuild ds = Some E ->
  core_unfold ds ps x = Accept (Some y) -> preserves x y.
Proof.
  intros path replay run. destruct (factor run) as (c&us&xs&b&->&->&head).
  apply arguments_preserve.
  destruct (Unfold.delta path replay head) as (ty&C&B&A&_&rc&rb&_&eq).
  intros X r. change (read ps 0 (EConst c us) = Some X) in r.
  rewrite rc in r. injection r as <-.
  exists B. split; [exact (deeper (Nat.le_0_l n) rb)|].
  cbn [read] in rc. destruct (arguments ps us) as [ls|]; [|discriminate].
  injection rc as <-. intros G T wf wg. exact (constant_cast wf wg (eq G)).
Qed.
End Spines.

Theorem delta_spine ds E ps G x y X T :
  Origin.reachable ds -> rebuild ds = Some E ->
  VEnvWF E -> VCtxWF E (length ps) G ->
  core_unfold ds ps x = Accept (Some y) ->
  read ps (length G) x = Some X -> VHasType E (length ps) G X T ->
  exists Y, read ps (length G) y = Some Y /\ VIsDefEq E (length ps) G X Y T.
Proof.
  intros path replay wf wg run r h.
  destruct (unfold_preserves path replay run r) as [Y [s step]].
  exists Y. exact (conj s (step G T wf wg h)).
Qed.

Print Assumptions deeper.
Print Assumptions rebuild_spine.
Print Assumptions factor.
Print Assumptions constant_path.
Print Assumptions constant_cast.
Print Assumptions application_cast.
Print Assumptions arguments_preserve.
Print Assumptions unfold_preserves.
Print Assumptions delta_spine.
