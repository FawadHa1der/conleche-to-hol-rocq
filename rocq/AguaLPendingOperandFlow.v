(** Close the mutually dependent numeric bounds by induction on actual
    execution. Every recursive descent gets its interner condition from
    the live operand rows and the bounds BEFORE that call. A later
    successful prefix may then use the new bounds. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState AguaLArenaMemory
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool AguaLArenaPromotionList
  AguaLPendingLqPath AguaLPendingScratchPool AguaLPendingHighRows
  AguaCheckerSourceProgram AguaLInlineBody AguaLPendingPinFootprint
  AguaLPendingWorkerInternerFrame AguaLPendingWorkerGraphCode AguaLPendingPoolSites
  AguaLPendingWorkerPoolPayload AguaLPendingWorkerPoolCursor AguaLPendingWorkerPoolEntry
  AguaLPendingHighIntern AguaLPendingHighShort AguaLPendingHighMath AguaLPendingHighFlow
  AguaLPendingTailSites AguaLPendingWorkerLeaves AguaLHeapUpdateDomains
  AguaLPendingOperandRouting AguaLPendingOperandRows AguaLPendingLiteralWrappers
  AguaLPendingLiteralBodies AguaLPendingLiteralGcd AguaLPendingLiteralSites.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState AguaLArenaMemory
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool AguaLArenaPromotionList
  AguaLPendingLqPath AguaLPendingScratchPool AguaLPendingHighRows.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingOperandFlow.
Local Notation P := AguaCheckerSourceProgram.

Module G := AguaLPendingWorkerGraphCode.
Module H := AguaLPendingWorkerPoolPayload.
Module E := AguaLPendingWorkerPoolEntry.
Module C := AguaLPendingWorkerPoolCursor.
Module J := AguaLPendingWorkerInternerFrame.
Module F := AguaLPendingPinFootprint.
Module I := AguaLPendingHighIntern.
Module A := AguaLPendingHighMath.
Module D := AguaLPendingHighFlow.
Module Wk := AguaLPendingWorkerLeaves.
Module Sites := AguaLPendingPoolSites.
Module R := AguaLPendingOperandRouting.
Module T := AguaLPendingLiteralWrappers.
Module B := AguaLPendingLiteralBodies.
Module S := AguaLPendingLiteralSites.
Local Opaque AguaCheckerSourceProgram W U set64.

Section Route.
Variable root : string.
Variable fuel : nat.
Variable actual : list word.
Variable initial : mem.
Local Notation site := (Reach root fuel actual initial).
Hypothesis Root : E.node root.
Hypothesis Entry : E.Entry initial.
Hypothesis Input : R.Inputs root initial actual.

Lemma reused owner k outputs f args s vs :
  site owner (Datatypes.S k) (Call outputs f args) s ->
  evalArgs args s = Ok vs -> C.Hot (heap s) -> H.Bounded (heap s) ->
  B.Reused f (State (heap s) (localsInit vs)).
Proof.
  intros Path Args [_ Hot] Before.
  destruct (E.path _ _ _ _ _ _ _ _ Root Entry Path) as [_ [_ [_ [Ready _]]]].
  pose proof (R.pair _ _ _ _ Input _ _ _ _ _ _ _ Path Args) as Pair.
  pose proof (fun o n => AguaLPendingOperandRows.recover (heap s) o n Ready Hot Before) as Use.
  split.
  - intros Name _. subst f. exact (Use _ _ (proj1 (Pair eq_refl))).
  - intro Name. subst f. unfold AguaLPendingLiteralGcd.Pick;cbn [locals].
    destruct (X64Words.eqb (localsInit vs 1) (W 0)).
    + exact (Use _ _ (proj2 (Pair eq_refl))).
    + exact (Use _ _ (proj1 (Pair eq_refl))).
Qed.

Lemma enter owner k outputs f args s values fd :
  site owner (Datatypes.S k) (Call outputs f args) s ->
  evalArgs args s = Ok values -> lookup P f = Some fd ->
  H.Bounded (heap s) -> S.AtFuel k (body fd) (State (heap s) (localsInit values)).
Proof.
  intros Path Args Lookup Before. destruct k as [|j];[exact I|].
  destruct (B.caller f) eqn:Allowed.
  - pose proof (C.path _ _ _ _ _ _ _ _ Root Entry Path) as At.
    inversion At as [c' s' Quiet|c' s' Safe Start|]; subst.
    + cbn [C.quiet] in Quiet. rewrite (B.visible _ Allowed) in Quiet. discriminate.
    + exact (B.scoped f fd j (State (heap s) (localsInit values)) Allowed Lookup Start
        (reused _ _ _ _ _ _ _ Path Args Start Before)).
  - destruct (E.path _ _ _ _ _ _ _ _ Root Entry Path) as [Safe _].
    cbn [B.W.safe] in Safe. apply andb_true_iff in Safe as [A1 _].
    apply andb_true_iff in A1 as [_ Good].
    exact (T.usual _ _ _ (B.closed _ B.checked _ _ Lookup Good Allowed)).
Qed.

Lemma leaf owner k outputs f args s values replies t :
  D.valid f args = true ->
  site owner (Datatypes.S k) (Call outputs f args) s ->
  evalArgs args s = Ok values ->
  invoke P (exec P k) f values s = Ok (replies,t) ->
  H.Bounded (heap s) -> T.Scoped k (Call outputs f args) s -> H.Bounded (heap t).
Proof.
  intros Good Path Args Run Before Scope.
  unfold D.valid in Good. apply orb_true_iff in Good as [Intern|Primitive].
  - apply andb_true_iff in Intern as [Accepted NotList].
    destruct (J.cover f Accepted) as [c [Valid Name]]. subst f.
    destruct (F.cases c CLevels) as [List|Other]; [subst c;discriminate NotList|].
    destruct (F.cases c CLit) as [Lit|Another].
    + subst c. pose proof (J.size CLit _ _ _ _ _ _ _ _ _ _ Path Args) as Len.
      change (List.length values = 2%nat) in Len.
      destruct values as [|o [|n [|z rest]]]; try discriminate Len.
      exact (I.invoke_pair CLit k o n s replies t (or_intror eq_refl)
        Run (Scope _ Args eq_refl) Before).
    + exact (keep _ _ (I.invoke_other c _ _ _ _ _ Valid Other Another Run) Before).
  - apply andb_true_iff in Primitive as [Pool Len].
    apply Nat.eqb_eq in Len.
    rewrite <- (@AguaLInlineBody.eval_args_length args s values Args) in Len.
    destruct (E.path _ _ _ _ _ _ _ _ Root Entry Path) as [_ [_ [_ [Ready _]]]].
    destruct (C.call _ _ _ _ _ _ _ _ _ _ _ _ _ Root Entry Pool Path Args Run) as [Hot _].
    pose proof (AguaLPendingTailSites.monotone root fuel actual initial Root Entry) as More.
    pose proof (fun Later => More owner k outputs f args s values replies t Later Path Args Run)
      as Grows.
    rewrite invoke_from_run in Run.
    destruct (run P k f values (heap s)) as [[vs out]|err] eqn:Call; [|discriminate].
    injection Run as Same Final. subst t.
    destruct (H.classify _ Pool) as [Short|Arith].
    + exact (AguaLPendingHighShort.effect _ _ _ _ _ _ Short Len Call (proj1 Ready) Hot Before).
    + exact (A.bounded _ _ _ _ _ _ Arith Len Call (proj1 Ready) Hot Grows Before).
Qed.

Lemma cycle k b c s t : T.Scoped k (While b c) s -> S.AtFuel k (While b c) t.
Proof. destruct k;[intros;exact I|intros Condition;exact Condition]. Qed.

Definition Sound n := forall c owner s r t,
  D.safe c = true -> site owner n c s ->
  exec P n c s = Ok (r,t) ->
  H.Bounded (heap s) -> S.AtFuel n c s -> H.Bounded (heap t).

Lemma next k : Sound k -> Sound (Datatypes.S k).
Proof.
  intros IH c. induction c as
    [|x e|a i e|a i e|c IHc d IHd|b c IHc d IHd|b c IHc|
     |es|xs f args|e|g e|a tier j e|dest di source si n|dest di source si n|
     x source j e classes|a u i e];
    intros owner s r t Safe Path Run Seen Scope;
    rewrite exec_unroll in Run; cbn [D.safe] in Safe; try discriminate Safe; cbn [step] in Run.
  - injection Run as Signal Last. subst t. exact Seen.
  - destruct (bind_ok Run) as [v [_ Result]]. injection Result as Signal Last.
    subst t. exact Seen.
  - destruct (bind_ok Run) as [j [Index Rest]]. destruct (bind_ok Rest) as [v [_ Result]].
    destruct (bound j (words (heap s) (tier0 a))); [|discriminate Result].
    injection Result as Signal Last. subst t.
    apply andb_true_iff in Safe as [Writes Away].
    exact (keep _ _ (D.basic _ _ (proj1 (G.plain s a i e j v Writes Index))
      (Wk.plain Sites.rules s a i j v Away Index)) Seen).
  - apply andb_true_iff in Safe as [A B]. destruct (bind_ok Run) as [[flag mid] [Prefix Rest]].
    assert (After : H.Bounded (heap mid)).
    { refine (IHc owner s flag mid A (@First _ _ _ _ _ _ _ _ _ Path) _ Seen (proj1 Scope)).
      rewrite exec_unroll. exact Prefix. }
    destruct flag.
    + refine (IHd owner mid r t B
        (@Second _ _ _ _ _ _ _ _ _ _ Path Prefix) _ After (proj2 Scope mid Prefix)).
      rewrite exec_unroll. exact Rest.
    + injection Rest as Signal Last. subst t. exact After.
    + injection Rest as Signal Last. subst t. exact After.
  - apply andb_true_iff in Safe as [A B]. destruct (bind_ok Run) as [value [Condition Result]].
    pose proof (@Branch _ _ _ _ _ _ _ _ _ _ _ Path Condition) as Chosen.
    destruct value.
    + refine (IHc owner s r t A Chosen _ Seen (proj1 Scope)). rewrite exec_unroll. exact Result.
    + refine (IHd owner s r t B Chosen _ Seen (proj2 Scope)). rewrite exec_unroll. exact Result.
  - destruct (bind_ok Run) as [value [Condition Result]]. destruct value.
    + destruct (bind_ok Result) as [[flag mid] [Body Rest]].
      assert (After : H.Bounded (heap mid)).
      { refine (IHc owner s flag mid Safe (@LoopBody _ _ _ _ _ _ _ _ _ Path Condition) _ Seen (T.usual k c s Scope)).
        rewrite exec_unroll. exact Body. }
      destruct flag.
      * exact (IH (While b c) owner mid r t Safe
          (@Iterate _ _ _ _ _ _ _ _ _ _ Path Condition Body) Rest After (cycle k b c s mid Scope)).
      * injection Rest as Signal Last. subst t. exact After.
      * injection Rest as Signal Last. subst t. exact After.
    + injection Result as Signal Last. subst t. exact Seen.
  - injection Run as Signal Last. subst t. exact Seen.
  - destruct (bind_ok Run) as [vs [_ Result]]. injection Result as Signal Last.
    subst t. exact Seen.
  - destruct (bind_ok Run) as [values [Args Rest]].
    destruct (bind_ok Rest) as [[replies mid] [Call Result]].
    injection Result as Signal Last. subst t. rewrite setLocs_heap.
    apply orb_true_iff in Safe as [Go|Stop].
    + unfold invoke in Call. destruct (lookup P f) as [fd|] eqn:Lookup; [|discriminate].
      destruct (bind_ok Call) as [[flag last] [Body Done]].
      injection Done as Replies Final. subst mid.
      exact (IH (body fd) f _ _ _ (D.closed _ D.checked _ _ Lookup Go)
        (@Descend _ _ _ _ _ _ _ _ _ _ _ _ Path Args Lookup) Body Seen
        (enter _ _ _ _ _ _ _ _ Path Args Lookup Seen)).
    + exact (leaf _ _ _ _ _ _ _ _ _ Stop Path Args Call Seen Scope).
  - destruct (bind_ok Run) as [v [_ ErrorCase]]. discriminate ErrorCase.
  - destruct (bind_ok Run) as [value [_ Rest0]]. destruct (bind_ok Rest0) as [j [_ Rest1]].
    destruct (bind_ok Rest1) as [v [_ Result]].
    destruct ((U j / 2 <? Z.of_nat (List.length (words (heap s) (tierA a value))))%Z);
      [|discriminate Result].
    injection Result as Signal Last. subst t.
    apply andb_true_iff in Safe as [Writes Away].
    exact (keep _ _ (D.basic _ _ (proj1 (G.tier (heap s) a u i e value j v Writes))
      (Wk.tier Sites.rules a value _ _ Away (AguaLHeapUpdateDomains.set32_heap_update _ _ _ _))) Seen).
Qed.

Theorem sound k : Sound k.
Proof.
  induction k as [|k IH]; [|exact (next _ IH)].
  intros c name s r t _ _ Run. discriminate Run.
Qed.

End Route.
End AguaLPendingOperandFlow.
