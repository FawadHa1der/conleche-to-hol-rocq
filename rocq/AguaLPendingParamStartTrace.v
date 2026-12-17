(** Actual check_a execution, following SliceTrace. Only
    newly activated persistent parameter rows require a producer
    return. The startup heap, all unrelated writes, both tiers of
    name insertion, and five scratch-only callers are discharged. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame AguaCheckerSourceProgram
  AguaLAbiLayout AguaLAbiInitialHeap AguaLDriverPhases AguaLPresizeLoaded
  AguaLPendingDriver AguaLPendingLqPath AguaLInlineBody AguaLPendingSliceTrace
  AguaLPendingSliceHandoff AguaLPendingParamStartChain AguaLPendingParamStartCode
  AguaLPendingParamStartSources AguaLPendingParamStartOpen AguaLPendingParamStartPush
  AguaLPendingParamStartIntern AguaCheckerTable AguaCheckerModeCode.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
  AguaLAbiLayout AguaLAbiInitialHeap AguaLDriverPhases AguaLPresizeLoaded
  AguaLPendingDriver AguaLPendingLqPath AguaLPendingParamStartChain AguaLPendingParamStartCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingParamStartTrace.
Local Notation P := AguaCheckerSourceProgram.

Local Opaque AguaCheckerSourceProgram W U abiFuelM checkerTable abiWords abiSz Nat.pow.
Section Loaded.
Variables input pins : list X64Words.byte.
Local Notation initial := (AguaLPendingSliceHandoff.loaded input pins).
Local Notation At := (AguaLPendingSliceTrace.site abiFuelM initial).
Definition Inserted owner k key m := exists outputs args s replies t i,
  At owner (Datatypes.S k) (Call outputs "intern_param" args) s /\
  heap s = m /\ evalArgs args s = Ok [key] /\
  invoke P (exec P k) "intern_param" [key] s = Ok (replies,t) /\
  N CParam m <= U i < N CParam (heap t) /\ Head CParam (heap t) i = key.
Definition Inserts := forall owner k m key,
  AguaLPendingParamStartSources.Produced input pins owner k m key ->
  Inserted owner k key m -> Chain m key.
Section Walk.
Variable Input : Inserts.
Definition Sound n :=
  forall c owner s r t,
    safe owner c = true ->
    At owner n c s ->
    Good (heap s) ->
    exec P n c s = Ok (r,t) ->
    Good (heap t).

Lemma descend k owner outputs f args s values replies t :
  Sound k -> ordinary f = true ->
  At owner (Datatypes.S k) (Call outputs f args) s ->
  evalArgs args s = Ok values ->
  invoke P (exec P k) f values s = Ok (replies,t) ->
  Good (heap s) -> Good (heap t).
Proof.
  intros IH Selected Path Args Call Before.
  unfold invoke in Call. destruct (lookup P f) as [fd|] eqn:Lookup; [|discriminate].
  destruct (bind_ok Call) as [[flag last] [Body Done]].
  injection Done as Replies Final. subst t.
  exact (IH (body fd) f _ _ _ (AguaLPendingParamStartCode.closed _ AguaLPendingParamStartCode.checked f fd Selected Lookup)
    (@Descend _ _ _ _ _ _ _ _ _ _ _ _ Path Args Lookup) Before Body).
Qed.


Lemma dispatch k owner outputs f args s values replies t :
  Sound k -> action owner f args = true ->
  At owner (Datatypes.S k) (Call outputs f args) s ->
  evalArgs args s = Ok values ->
  invoke P (exec P k) f values s = Ok (replies,t) ->
  Good (heap s) -> Good (heap t).
Proof.
  intros IH Safe Path Args Run Before.
  unfold action in Safe. apply orb_true_iff in Safe as [Ordinary|Special].
  { exact (descend _ _ _ _ _ _ _ _ _ IH Ordinary Path Args Run Before). }
  apply orb_true_iff in Special as [Name|Param].
  - apply andb_true_iff in Name as [Writer Tier].
    destruct (pushed _ _ _ Tier Args) as (u & xs & Eq & Small). subst values.
    unfold pushes in Writer. apply orb_true_iff in Writer as [Left|Number].
    + apply orb_true_iff in Left as [Anon|Str].
      * apply String.eqb_eq in Anon. subst f.
        refine (AguaLPendingParamStartPush.names CAnon k u xs s replies t
          ltac:(discriminate) Run _ Before).
        exists [W 0]. exact (AguaLPendingParamStartPush.anon _ _ _ _ _ _ Small Run).
      * apply String.eqb_eq in Str. subst f.
        exact (AguaLPendingParamStartPush.names CStr k u xs s replies t ltac:(discriminate) Run
          (AguaLPendingParamStartPush.str _ _ _ _ _ _ Small Run) Before).
    + apply String.eqb_eq in Number. subst f.
      exact (AguaLPendingParamStartPush.names CNum k u xs s replies t ltac:(discriminate) Run
        (AguaLPendingParamStartPush.num _ _ _ _ _ _ Small Run) Before).
  - apply andb_true_iff in Param as [Choice Size].
    apply andb_true_iff in Choice as [Owner Intern].
    rewrite <- (@AguaLInlineBody.eval_args_length args s values Args) in Size.
    destruct values as [|key [|a rest]]; try discriminate Size.
    apply String.eqb_eq in Intern. subst f.
    apply orb_true_iff in Owner as [Selected|Scratch].
    + pose proof (AguaLPendingParamStartSources.source input pins owner k outputs args s key
        (classify _ Selected) Path Args) as Origin.
      refine (AguaLPendingParamStartIntern.insert _ _ _ _ _ Run _ Before).
      intros i Live Written. apply (Input _ _ _ _ Origin).
      exists outputs,args,s,replies,t,i.
      exact (conj Path (conj eq_refl (conj Args (conj Run (conj Live Written))))).
    + exact (AguaLPendingParamStartIntern.open_intern _ _ _ _ _
        (AguaLPendingParamStartOpen.flag _ _ _ _ _ _ Path Scratch) Run Before).
Qed.
Lemma next k :
  (forall j, (j < Datatypes.S k)%nat -> Sound j) ->
  Sound (Datatypes.S k).
Proof.
  intros IH c. induction c as
    [|x e|a j e|a j e|c IHc d IHd|b c IHc d IHd|b c IHc|
     |es|xs f args|e|g e|a tier j e|dest di source si n|dest di source si n|
     x source j e classes|a tier j e];
    intros owner s r t Safe Path Before Run;
    cbn [safe] in Safe;
    try match type of Run with
    | exec _ _ ?code _ = _ => exact (primitive k code s r t Safe Run Before)
    end;
    rewrite exec_unroll in Run.
  - apply andb_true_iff in Safe as [A B]. cbn [step] in Run.
    destruct (bind_ok Run) as [[flag mid] [Prefix Rest]].
    assert (After : Good (heap mid)).
    { apply (IHc owner s flag mid A (@First _ _ _ _ _ _ _ _ _ Path) Before).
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
    + apply (IHc owner s r t A Chosen Before). rewrite exec_unroll. exact Result.
    + apply (IHd owner s r t B Chosen Before). rewrite exec_unroll. exact Result.
  - cbn [step] in Run. destruct (bind_ok Run) as [value [Condition Result]].
    destruct value.
    + destruct (bind_ok Result) as [[flag mid] [Body Rest]].
      assert (After : Good (heap mid)).
      { apply (IHc owner s flag mid Safe (@LoopBody _ _ _ _ _ _ _ _ _ Path Condition) Before).
        rewrite exec_unroll. exact Body. }
      destruct flag.
      * exact (IH k ltac:(lia) (While b c) owner mid r t Safe
          (@Iterate _ _ _ _ _ _ _ _ _ _ Path Condition Body) After Rest).
      * injection Rest as Signal Last. subst t. exact After.
      * injection Rest as Signal Last. subst t. exact After.
    + injection Result as Signal Last. subst t. exact Before.
  - cbn [step] in Run.
    destruct (bind_ok Run) as [values [Args Rest]].
    destruct (bind_ok Rest) as [[replies mid] [Call Result]].
    injection Result as Signal Last. subst t. rewrite setLocs_heap.
    exact (dispatch _ _ _ _ _ _ _ _ _ (IH k ltac:(lia)) Safe Path Args Call Before).
Qed.

Lemma sound : forall k, Sound k.
Proof.
  intro k. induction k as [k IH] using lt_wf_ind.
  destruct k as [|j].
  - intros c name s r t _ _ _ Run. discriminate.
  - exact (next j IH).
Qed.

Lemma empty : Good initial.
Proof.
  intros i Live.
  assert (Zero : count (constructorSchema CParam) initial (W 0) = W 0).
  { unfold AguaLPendingSliceHandoff.loaded,count,initialHeap,readWord. apply load_heap_zero. }
  unfold N in Live. rewrite Zero,zero_unsigned in Live. pose proof (U_range i). lia.
Qed.
Lemma check_a vs t :
  invoke P (exec P abiFuelM) "check_a" [W 0] (State initial (localsInit [])) = Ok (vs,t) ->
  Good (heap t).
Proof.
  intro Run. unfold invoke in Run.
  destruct (lookup P "check_a") as [fd|] eqn:Lookup; [|discriminate].
  destruct (bind_ok Run) as [[r last] [Body Done]].
  injection Done as Values Final. subst t.
  exact (sound abiFuelM (body fd) "check_a" _ _ _
    (AguaLPendingParamStartCode.closed _ AguaLPendingParamStartCode.checked "check_a" fd eq_refl Lookup)
    (@Begin "check_a" abiFuelM [W 0] initial fd Lookup)
    empty Body).
Qed.
Theorem handoff m n : Handoff input pins m n -> Good m.
Proof.
  intros [Phase _]. unfold phaseA,run in Phase.
  destruct (invoke P (exec P abiFuelM) "check_a" [W 0] (State
      (setGlobal (initialHeap checkerTable input pins) checkerMode (W 3)) (localsInit [])))
    as [[vs t]|err] eqn:Run; cbn [bind] in Phase;[|discriminate].
  injection Phase as _ Heap. subst m. exact (check_a _ _ Run).
Qed.
End Walk.
End Loaded.
End AguaLPendingParamStartTrace.
