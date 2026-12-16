(** Reduce the real intern_all_pins execution to persistent constructor
    insertions. All effects outside these sites are discharged, including
    the checked pool writers, memo updates and scratch-tier dispatches.
    An insertion must occur along an actual prefix from this initial heap. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaPoolPrefix AguaLPendingGraphState AguaLPendingPinResources AguaLPendingPinEffects
  AguaLPendingPinLiteral AguaLPendingLqPath
  AguaLPendingPinPool AguaLPendingPinStack AguaLInlineBody
  AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaPoolPrefix AguaLPendingGraphState AguaLPendingPinResources AguaLPendingPinEffects
  AguaLPendingPinLiteral AguaLPendingLqPath.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingGraphPins.
Local Notation P := AguaCheckerSourceProgram.

Local Opaque AguaCheckerSourceProgram W U add run.

Definition Leaves x fuel initial :=
  forall owner k outputs f args s tail replies t,
    In f pushes ->
    site fuel initial owner (Datatypes.S k) (Call outputs f args) s ->
    evalArgs args s = Ok (W 0 :: tail) ->
    invoke P (exec P k) f (W 0 :: tail) s = Ok (replies,t) ->
    Current x (heap s) -> Current x (heap t).

Lemma listed f : push f = true -> In f pushes.
Proof.
  unfold push. intro Yes. apply existsb_exists in Yes as (g & Member & Same).
  apply String.eqb_eq in Same. subst g. exact Member.
Qed.

Section Prefix.
Variable base : graphs.
Variable fuel : nat.
Variable initial : mem.

Definition Sound n :=
  forall c owner s r t,
    safe c = true ->
    site fuel initial owner n c s ->
    Current base (heap s) ->
    exec P n c s = Ok (r,t) ->
    Current base (heap t).

Lemma descend k owner outputs f args s values replies t :
  Sound k -> ordinary f = true ->
  site fuel initial owner (Datatypes.S k) (Call outputs f args) s ->
  evalArgs args s = Ok values ->
  invoke P (exec P k) f values s = Ok (replies,t) ->
  Current base (heap s) -> Current base (heap t).
Proof.
  intros IH Selected Path Args Call Good.
  unfold invoke in Call. destruct (lookup P f) as [fd|] eqn:Lookup; [|discriminate].
  destruct (bind_ok Call) as [[flag last] [Body Done]].
  injection Done as Replies Final. subst t.
  exact (IH (body fd) f _ _ _ (closed _ checked f fd Selected Lookup)
    (@Descend _ _ _ _ _ _ _ _ _ _ _ _ Path Args Lookup) Good Body).
Qed.

Lemma dispatch k owner outputs f args s values replies t :
  Leaves base fuel initial -> (forall j, (j < Datatypes.S k)%nat -> Sound j) ->
  action f args = true ->
  site fuel initial owner (Datatypes.S k) (Call outputs f args) s ->
  evalArgs args s = Ok values ->
  invoke P (exec P k) f values s = Ok (replies,t) ->
  Current base (heap s) -> Current base (heap t).
Proof.
  intros Support IH Safe Path Args Run Live.
  unfold action in Safe. apply orb_true_iff in Safe as [Push|Others].
  - apply andb_true_iff in Push as [Leaf Zero].
    destruct (first_argument _ _ _ Zero Args) as [tail Equal]. subst values.
    exact (Support owner k outputs f args s tail replies t (listed _ Leaf) Path Args Run Live).
  - apply orb_true_iff in Others as [Ordinary|Pool].
    + exact (descend _ _ _ _ _ _ _ _ _ (IH k ltac:(lia)) Ordinary Path Args Run Live).
    + apply orb_true_iff in Pool as [Literal|Copy].
      * apply String.eqb_eq in Literal. subst f.
        destruct (@invoke_body _ _ _ _ _ _ _ _ lit_code Run)
          as (r & last & Body & _ & Final).
        subst t. destruct k as [|n]; [discriminate Body|].
        rewrite exec_unroll in Body.
        assert (Back : Continue base fuel initial n).
        { intros os es u ws answers after Reached Input Call Good.
          exact (descend n "rom_lit" os "intern_lit" es u ws answers after
            (IH n ltac:(lia)) eq_refl Reached Input Call Good). }
        exact (walk base fuel initial n values s r last Back
          (@Descend _ _ _ _ _ _ _ _ _ _ _ _ Path Args lit_code) Body Live).
      * apply andb_true_iff in Copy as [Kind Size].
        rewrite <- (@AguaLInlineBody.eval_args_length args s values Args) in Size.
        destruct values as [|a [|b [|extra rest]]]; try discriminate Size.
        apply orb_true_iff in Kind as [Put|Stack].
        -- apply String.eqb_eq in Put. subst f.
           exact (AguaLPendingPinPool.put _ _ _ _ _ _ _ Live Run).
        -- apply String.eqb_eq in Stack. subst f.
           exact (AguaLPendingPinStack.stack _ _ _ _ _ _ _ Live Run).
Qed.

Lemma next k :
  Leaves base fuel initial ->
  (forall j, (j < Datatypes.S k)%nat -> Sound j) ->
  Sound (Datatypes.S k).
Proof.
  intros Support IH c. induction c as
    [|x e|a j e|a j e|c IHc d IHd|b c IHc d IHd|b c IHc|
     |es|xs f args|e|g e|a tier j e|dest di source si n|dest di source si n|
     x source j e classes|a tier j e];
    intros owner s r t Safe Path Good Run;
    cbn [safe] in Safe;
    try match type of Run with
    | exec _ _ ?code _ = _ => exact (simple base k code s r t Safe Run Good)
    end;
    rewrite exec_unroll in Run.
  - apply andb_true_iff in Safe as [A B]. cbn [step] in Run.
    destruct (bind_ok Run) as [[flag mid] [Prefix Rest]].
    assert (After : Current base (heap mid)).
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
    + apply orb_true_iff in A as [Scratch|Plain].
      * exact (False_rect _ (impossible _ _ _ Good Condition Scratch)).
      * apply (IHc owner s r t Plain Chosen Good). rewrite exec_unroll. exact Result.
    + apply (IHd owner s r t B Chosen Good). rewrite exec_unroll. exact Result.
  - cbn [step] in Run. destruct (bind_ok Run) as [value [Condition Result]].
    destruct value.
    + destruct (bind_ok Result) as [[flag mid] [Body Rest]].
      assert (After : Current base (heap mid)).
      { apply (IHc owner s flag mid Safe (@LoopBody _ _ _ _ _ _ _ _ _ Path Condition) Good).
        rewrite exec_unroll. exact Body. }
      destruct flag.
      * exact (IH k ltac:(lia) (While b c) owner mid r t Safe
          (@Iterate _ _ _ _ _ _ _ _ _ _ Path Condition Body) After Rest).
      * injection Rest as Signal Last. subst t. exact After.
      * injection Rest as Signal Last. subst t. exact After.
    + injection Result as Signal Last. subst t. exact Good.
  - cbn [step] in Run.
    destruct (bind_ok Run) as [values [Args Rest]].
    destruct (bind_ok Rest) as [[replies mid] [Call Result]].
    injection Result as Signal Last. subst t. rewrite setLocs_heap.
    exact (dispatch _ _ _ _ _ _ _ _ _ Support IH Safe Path Args Call Good).
Qed.

Lemma sound : Leaves base fuel initial -> forall k, Sound k.
Proof.
  intros Support k. induction k as [k IH] using lt_wf_ind.
  destruct k as [|j].
  - intros c name s r t _ _ _ Run. discriminate.
  - exact (next j Support IH).
Qed.
End Prefix.

Theorem intern x fuel first pv pinned :
  Observed x (heap first) -> Closed x -> Resources (heap first) ->
  Leaves x fuel (heap first) ->
  invoke P (exec P fuel) "intern_all_pins" [] first = Ok (pv,pinned) ->
  Current x (heap pinned).
Proof.
  intros StateAt Off Live Support Run.
  unfold invoke in Run.
  destruct (lookup P "intern_all_pins") as [fd|] eqn:Lookup; [|discriminate].
  destruct (bind_ok Run) as [[r last] [Body Done]].
  injection Done as Values Final. subst pinned.
  exact (sound _ _ _ Support fuel (body fd) "intern_all_pins" _ _ _
    (closed _ checked "intern_all_pins" fd eq_refl Lookup)
    (@Begin "intern_all_pins" fuel [] (heap first) fd Lookup)
    (begin_state _ _ StateAt Off Live) Body).
Qed.

End AguaLPendingGraphPins.
Print Assumptions AguaLPendingGraphPins.listed
  AguaLPendingGraphPins.dispatch
  AguaLPendingGraphPins.sound
  AguaLPendingGraphPins.intern.
