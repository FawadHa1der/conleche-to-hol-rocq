(** Derive a rectangular cost and typed equation independently of
    the particular recursor syntax. *)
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
Section Reflect.
Context {ds:environment} {ps:list name} {g:Syntax.context}
  {tr:list VDecl} {E:VEnv} {d:nat} (formed:chunks ds)
  (state:certified ds tr E).


Record stage e h : Prop := {
  value : settled h;
  valid : checked ds ps h;
  sound : @preserves E ps d e h;
  cost : exists j, profile ds ps g e h j
}.

Lemma identity e j : settled e -> checked ds ps e -> profile ds ps g e e j -> stage e e.
Proof.
  intros a b c. constructor;eauto.
  intros X r. exists X. auto.
Qed.

Definition reflects k :=
  forall e X h, read ps d e = Some X ->
    core (S k) ds ps g e = Accept h -> stage e h.

Theorem rounds k : reflects k -> forall r e X y, read ps d e = Some X ->
  whnf_loop r (checker k ds ps) k ds ps g e = Accept y ->
  settled y /\ checked ds ps y /\ @preserves E ps d e y /\
  exists b, 0 < turns b /\ completes ds ps g e y b.
Proof.
  intro inner. induction r as [|r ih];intros e X y rd run; [discriminate|].
  unfold whnf_loop in run. cbn [run_whnf_rounds] in run.
  destruct (whnf_round_step _ _ _ _ _ _) as [reply| |] eqn:act;try discriminate.
  destruct (round_cases (no_nat formed) act) as (h & c & hook & fin).
  destruct (inner e X h rd c) as [nf good step [j work]].
  destruct reply as [z|z].
  - injection run as ->. destruct fin as [-> finish].
    split;[assumption|]. split;[assumption|]. split;[exact step|].
    exists (last j). split;[apply Nat.lt_0_succ|]. exists y. split;[exact work|].
    intros s f input a. unfold whnf_loop. cbn [run_whnf_rounds].
    rewrite (outer (no_nat formed) hook a). unfold finish_whnf_unfold. now rewrite finish.
  - assert (unfolds : core_unfold ds ps h = Accept (Some z)).
    { rewrite (outer (no_nat formed) hook c) in act.
      unfold finish_whnf_unfold in act. destruct (core_unfold _ _ _) as [[a|]| |];try discriminate.
      now injection act as ->. }
    pose proof (compose step (jump_equal formed state fin)) as path.
    destruct (path _ rd) as [Z [rz _]].
    destruct (ih z Z y rz run) as (nf' & good' & next & b & pos & done).
    split;[exact nf'|]. split;[exact good'|]. split;[exact (compose path next)|].
    exists (resume j b). split;[apply Nat.lt_0_succ|]. exists h. split;[exact work|].
    intros s f input a. unfold whnf_loop. cbn [run_whnf_rounds].
    rewrite (outer (no_nat formed) hook a). unfold finish_whnf_unfold.
    rewrite unfolds. exact (NestedPlan.loop pos done s f).
Qed.

Theorem major_run k t X y : reflects k -> read ps d t = Some X ->
  whnf_method (checker (S k) ds ps) g t = Accept y ->
  checked ds ps y /\ @preserves E ps d t y /\
  exists a, forall j, whnf_method (checker (S j) ds ps) g t = timed a j y.
Proof.
  intros inner rd run.
  destruct (@rounds k inner limit t X y rd run) as (_ & good & path & b & pos & done).
  split;[exact good|]. split;[exact path|]. exists (need b).
  pose proof (NestedPlan.loop pos done limit) as eq.
  change (whnf_loop limit (checker k ds ps) k ds ps g t = Accept y) in run.
  rewrite eq in run. destruct (turns b <=? limit);[exact eq|discriminate].
Qed.
End Reflect.

(** A rule inspection either misses or supplies a continuation two
    levels below this head. In both cases the major runs first. *)
Section Active.
Context {ds:environment} {ps:list name} {g:Syntax.context}
  {tr:list VDecl} {E:VEnv} {d:nat} (formed:chunks ds)
  (state:certified ds tr E).
Variables (e t:expr) (pick:expr -> option expr).

Definition follow k z :=
  match pick z with Some w => core k ds ps g w | None => Accept e end.

Lemma active k X h :
  (forall j, j < S k -> @reflects ds ps g E d j) ->
  read ps d e = Some X -> core (S (S k)) ds ps g e = Accept h ->
  settled e -> checked ds ps e -> (exists T, read ps d t = Some T) ->
  core 1 ds ps g e = Decline OutOfFuel ->
  (exists z, whnf_method (checker (S k) ds ps) g t = Accept z) ->
  (forall j, whnf_method (checker (S j) ds ps) g t = Decline OutOfFuel ->
      core (S (S j)) ds ps g e = Decline OutOfFuel) ->
  (forall z Y, read ps d z = Some Y -> checked ds ps z ->
    @preserves E ps d t z ->
    (forall j, whnf_method (checker (S j) ds ps) g t = Accept z ->
         core (S (S j)) ds ps g e = follow j z) /\
    (forall w, pick z = Some w -> @preserves E ps d e w)) ->
  @stage ds ps g E d e h.
Proof.
  intros ih rd run nf ok [T rt] short [z maj] fail step.
  destruct (@major_run ds ps g tr E d formed state k t T z (ih k (le_n _)) rt maj)
    as (good & path & a & inside).
  destruct (path T rt) as [Y [rz _]].
  destruct (step z Y rz good path) as [hit eq].
  rewrite (hit _ maj) in run. unfold follow in run,hit.
  destruct (pick z) as [w|] eqn:next.
  - specialize (eq w eq_refl). destruct (eq X rd) as [W [rw _]].
    destruct k as [|k];[discriminate|].
    destruct (ih k ltac:(lia) w W h rw run) as [f v rest [b continuation]].
    constructor;[exact f|exact v|exact (compose eq rest)|].
    exists (Nat.max (S a) (S (S b))). intros [|j];[exact short|].
    specialize (inside j). unfold timed in inside |- *.
    destruct (Nat.leb_spec a j).
    + rewrite (hit j inside). destruct j as [|j].
      * destruct (Nat.leb_spec (Nat.max (S a) (S (S b))) 1);[lia|reflexivity].
      * rewrite continuation. unfold timed. destruct (Nat.leb_spec b j),
          (Nat.leb_spec (Nat.max (S a) (S (S b))) (S (S j)));try lia;reflexivity.
    + rewrite (fail _ inside). destruct (Nat.leb_spec (Nat.max (S a) (S (S b))) (S j));try lia;reflexivity.
  - injection run as <-. apply (identity (j:=S a));[exact nf|exact ok|].
    intros [|j];[exact short|]. specialize (inside j). unfold timed in inside |- *.
    cbn [Nat.leb]. destruct (a <=? j);[exact (hit _ inside)|exact (fail _ inside)].
Qed.
End Active.

Print Assumptions identity.
Print Assumptions rounds.
Print Assumptions major_run.
Print Assumptions active.
