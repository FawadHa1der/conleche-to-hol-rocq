(** Structural induction over all statement forms, with fuel induction
    for recursive calls and loop re-entry. The only external facts about
    interior states concern the four concrete positive-miss paths. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLBceLoads AguaLBceState
  AguaLEnvPromoteCv AguaLPendingLqSlots AguaLPendingLqFrame
  AguaLPendingLqSites AguaLPendingLqSiteStep AguaLPendingLqPath
  AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLBceLoads AguaLBceState
  AguaLEnvPromoteCv AguaLPendingLqSlots AguaLPendingLqSites
  AguaLPendingLqSiteStep AguaLPendingLqPath.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingLqRecursive.

Local Opaque AguaCheckerSourceProgram W U add run.
Local Notation P := AguaCheckerSourceProgram.

Section Root.
Variable root : string.
Variable fuel : nat.
Variable actual : list word.
Variable initial : mem.
Local Notation AtStmt := (Reach root fuel actual initial).
Local Notation Ready := (Inputs root fuel actual initial).

Definition Sound names levels z n :=
  forall c owner s r t,
    safe owner c = true ->
    AtStmt owner n c s ->
    Valid (heap s) names levels z ->
    exec P n c s = Ok (r,t) ->
    Valid (heap t) names levels z.

Lemma next names levels z k :
  Ready names levels z -> Sound names levels z k ->
  Sound names levels z (Datatypes.S k).
Proof.
  intros Support IH c. induction c as
    [|x e|a j e|a j e|c IHc d IHd|b c IHc d IHd|b c IHc|
     |es|xs f args|e|g e|a tier j e|dest di source si n|dest di source si n|
     x source j e classes|a tier j e];
    intros owner s r t Safe Path Good Run;
    rewrite exec_unroll in Run; cbn [safe] in Safe;
    try match type of Run with
    | step _ _ ?code _ = _ =>
        exact (AguaLPendingLqFrame.framed _ _ _ _ _
          (primitive_frame P k code s r t Safe Run) Good)
    end.
  - apply andb_true_iff in Safe as [A B]. cbn [step] in Run.
    destruct (bind_ok Run) as [[flag mid] [Prefix Rest]].
    assert (After : Valid (heap mid) names levels z).
    { apply (IHc owner s flag mid A (@First _ _ _ _ _ _ _ _ _ Path) Good).
      rewrite exec_unroll. exact Prefix. }
    destruct flag.
    + apply (IHd owner mid r t B (@Second _ _ _ _ _ _ _ _ _ _ Path Prefix) After).
      rewrite exec_unroll. exact Rest.
    + injection Rest as Signal Last. subst t. exact After.
    + injection Rest as Signal Last. subst t. exact After.
  - apply andb_true_iff in Safe as [A B]. cbn [step] in Run.
    destruct (bind_ok Run) as [value [Condition Result]].
    pose proof (@Branch _ _ _ _ _ _ _ _ _ _ _ Path Condition) as Chosen.
    destruct value.
    + apply (IHc owner s r t A Chosen Good). rewrite exec_unroll. exact Result.
    + apply (IHd owner s r t B Chosen Good). rewrite exec_unroll. exact Result.
  - cbn [step] in Run. destruct (bind_ok Run) as [value [Condition Result]].
    destruct value.
    + destruct (bind_ok Result) as [[flag mid] [Body Rest]].
      assert (After : Valid (heap mid) names levels z).
      { apply (IHc owner s flag mid Safe (@LoopBody _ _ _ _ _ _ _ _ _ Path Condition) Good).
        rewrite exec_unroll. exact Body. }
      destruct flag.
      * exact (IH (While b c) owner mid r t Safe
          (@Iterate _ _ _ _ _ _ _ _ _ _ Path Condition Body) After Rest).
      * injection Rest as Signal Last. subst t. exact After.
      * injection Rest as Signal Last. subst t. exact After.
    + injection Result as Signal Last. subst t. exact Good.
  - cbn [step] in Run.
    destruct (bind_ok Run) as [values [Args Rest]].
    destruct (bind_ok Rest) as [[replies mid] [Call Result]].
    injection Result as Signal Last. subst t. rewrite setLocs_heap.
    destruct (String.eqb f "lvl_eq_c") eqn:Kind.
    + apply String.eqb_eq in Kind. subst f.
      exact (AguaLPendingLqPath.leaf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        Support Good Path Safe Args Call).
    + unfold invoke in Call. destruct (lookup P f) as [fd|] eqn:Lookup; [|discriminate].
      destruct (bind_ok Call) as [[flag last] [Body Done]].
      injection Done as Replies Final. subst mid.
      exact (IH (body fd) f _ _ _ (closed _ checked f fd Safe Lookup)
        (@Descend _ _ _ _ _ _ _ _ _ _ _ _ Path Args Lookup) Good Body).
Qed.

Theorem sound names levels z :
  Ready names levels z -> forall k, Sound names levels z k.
Proof.
  intro Support. induction k as [|k IH].
  - intros c owner s r t _ _ _ Run. discriminate.
  - exact (next _ _ _ _ Support IH).
Qed.

Theorem preserved names levels z replies t :
  core root = true ->
  Valid initial names levels z -> Ready names levels z ->
  run P fuel root actual initial = Ok (replies,t) ->
  Valid t names levels z.
Proof.
  intros Selected Good Support Run.
  pose proof (from_run _ _ _ _ _ _ Run) as Call. unfold invoke in Call.
  destruct (lookup P root) as [fd|] eqn:Lookup; [|discriminate].
  destruct (bind_ok Call) as [[r last] [Body Done]].
  injection Done as Values Same. rewrite <- Same.
  exact (sound _ _ _ Support fuel (body fd) root _ _ _
    (closed _ checked _ _ Selected Lookup)
    (@Begin _ _ _ _ _ Lookup) Good Body).
Qed.
End Root.
End AguaLPendingLqRecursive.
Print Assumptions
  AguaLPendingLqRecursive.next
  AguaLPendingLqRecursive.sound
  AguaLPendingLqRecursive.preserved.
