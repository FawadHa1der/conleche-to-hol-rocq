(** A completed ordinary statement preserves prior level-list offsets and
    lengths on both tiers. The interner and pool cases use the existing
    push/read frames. This is the CLevels analogue of OperandRows. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState AguaLArenaMemory
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
  AguaLArenaPool AguaLArenaPoolAddress AguaLPendingScratchPool
  AguaCheckerSourceProgram AguaLPendingWorkerGraphCode AguaLPendingWorkerPoolRows
  AguaLPendingWorkerPushRows AguaLPendingPinFootprint AguaLPendingWorkerInternerFrame
  AguaLPendingPersistentCode AguaLPendingNameFrame AguaLProtectedControlCell.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState AguaLArenaMemory
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
  AguaLArenaPool AguaLArenaPoolAddress AguaLPendingScratchPool
  AguaLPendingPersistentCode AguaLProtectedControlCell.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempReplacementRows.
Local Notation P := AguaCheckerSourceProgram.

Local Opaque AguaCheckerSourceProgram set64 U W.

Definition Saved m o n :=
  exists u i, U u < 2 /\ (u = W 0 \/ readWord m (tier0 1) (W 1) <> W 0) /\
    U i < U (count (constructorSchema CLevels) m u) /\
    field (constructorSchema CLevels) m u i (W 0) = o /\
    field (constructorSchema CLevels) m u i (W 1) = n.

Definition Old m t := forall u, U u < 2 -> AguaLPendingWorkerPushRows.Before CLevels m t u.
Lemma transfer m t o n : Old m t ->
  readWord t (tier0 1) (W 1) = readWord m (tier0 1) (W 1) ->
  Saved m o n -> Saved t o n.
Proof.
  intros Keep Flag (u & i & Small & Open & Live & Off & Len).
  destruct (Keep u Small) as [Count Read].
  exists u,i. split; [exact Small|]. split; [now rewrite Flag|].
  split; [exact (Z.lt_le_trans _ _ _ Live Count)|]. split.
  - exact (eq_trans (Read i Live (W 0) eq_refl) Off).
  - exact (eq_trans (Read i Live (W 1) eq_refl) Len).
Qed.
Lemma refl m : Old m m.
Proof. exact (proj1 (AguaLPendingWorkerPoolRows.refl _) CLevels). Qed.
Lemma trans m t v : Old m t -> Old t v -> Old m v.
Proof.
  intros First Last u Small. destruct (First u Small) as [N Read].
  destruct (Last u Small) as [N' Read']. split; [exact (Z.le_trans _ _ _ N N')|].
  intros i Live f Width.
  exact (eq_trans (Read' i (Z.lt_le_trans _ _ _ Live N) f Width) (Read i Live f Width)).
Qed.
Lemma frame m t : StoreReadFrame (constructorSchema CLevels) m t -> Old m t.
Proof.
  intros Frame u Small. exact (proj1 (AguaLPendingWorkerPushRows.same CLevels m t u []
    (read_frame_count _ _ _ Frame _ Small) (fun i j => read_framed_field _ _ _ _ _ _ Frame))).
Qed.
Lemma leaf k f vs s replies t : AguaLPendingWorkerGraphCode.leaf f = true ->
  invoke P (exec P k) f vs s = Ok (replies,t) -> Old (heap s) (heap t).
Proof.
  intros Good Call. unfold AguaLPendingWorkerGraphCode.leaf in Good. apply orb_true_iff in Good as [Intern|Pool].
  - destruct (AguaLPendingWorkerInternerFrame.cover _ Intern) as [c [Valid Name]]. subst f.
    destruct (AguaLPendingPinFootprint.cases c CLevels) as [Same|Diff].
    + subst c. exact (proj1 (AguaLPendingWorkerPoolRows.call k "intern_ls" _ _ _ _
        (AguaLPendingWorkerPoolRows.sound k) eq_refl Call) CLevels).
    + exact (frame _ _ (AguaLPendingPinFootprint.other _ _ _ _
        (AguaLPendingWorkerInternerFrame.frame _ _ _ _ _ _ Valid Call) Diff)).
  - exact (proj1 (AguaLPendingWorkerPoolRows.rows _ _ _ _ _ _ Pool Call) CLevels).
Qed.

Definition Sound n := forall c s r t, AguaLPendingWorkerGraphCode.safe c = true ->
  exec P n c s = Ok (r,t) -> Old (heap s) (heap t).
Lemma next k : Sound k -> Sound (Datatypes.S k).
Proof.
  intros IH c. induction c as
    [|x e|a i e|a i e|c IHc d IHd|b c IHc d IHd|b c IHc|
     |es|xs f args|e|g e|a tier j e|dest di source si n|dest di source si n|
     x source j e classes|a u i e];
    intros s r t Safe Run;
    rewrite exec_unroll in Run; cbn [AguaLPendingWorkerGraphCode.safe] in Safe; try discriminate Safe; cbn [step] in Run.
  - injection Run as Signal Last. subst t. apply refl.
  - destruct (bind_ok Run) as [v [_ Result]]. injection Result as Signal Last.
    subst t. apply refl.
  - destruct (bind_ok Run) as [j [Index Rest]]. destruct (bind_ok Rest) as [v [_ Result]].
    destruct (bound j (words (heap s) (tier0 a))); [|discriminate Result].
    injection Result as Signal Last. subst t.
    exact (frame _ _ (proj1 (AguaLPendingWorkerGraphCode.plain s a i e j v Safe Index) CLevels)).
  - apply andb_true_iff in Safe as [A1 B1]. destruct (bind_ok Run) as [[flag mid] [Prefix Rest]].
    assert (After : Old (heap s) (heap mid)).
    { refine (IHc s flag mid A1 _). rewrite exec_unroll. exact Prefix. }
    destruct flag.
    + refine (trans _ _ _ After (IHd mid r t B1 _)). rewrite exec_unroll. exact Rest.
    + injection Rest as Signal Last. subst t. exact After.
    + injection Rest as Signal Last. subst t. exact After.
  - apply andb_true_iff in Safe as [A1 B1]. destruct (bind_ok Run) as [value [_ Result]].
    destruct value.
    + refine (IHc s r t A1 _). rewrite exec_unroll. exact Result.
    + refine (IHd s r t B1 _). rewrite exec_unroll. exact Result.
  - destruct (bind_ok Run) as [value [_ Result]]. destruct value.
    + destruct (bind_ok Result) as [[flag mid] [Body Rest]].
      assert (After : Old (heap s) (heap mid)).
      { refine (IHc s flag mid Safe _). rewrite exec_unroll. exact Body. }
      destruct flag.
      * exact (trans _ _ _ After (IH (While b c) mid r t Safe Rest)).
      * injection Rest as Signal Last. subst t. exact After.
      * injection Rest as Signal Last. subst t. exact After.
    + injection Result as Signal Last. subst t. apply refl.
  - injection Run as Signal Last. subst t. apply refl.
  - destruct (bind_ok Run) as [vs [_ Result]]. injection Result as Signal Last.
    subst t. apply refl.
  - destruct (bind_ok Run) as [values [_ Rest]].
    destruct (bind_ok Rest) as [[replies mid] [Call Result]].
    injection Result as Signal Last. subst t. rewrite setLocs_heap.
    apply orb_true_iff in Safe as [Go|Stop].
    + unfold invoke in Call. destruct (lookup P f) as [fd|] eqn:Lookup; [|discriminate].
      destruct (bind_ok Call) as [[flag last] [Body Done]].
      injection Done as Replies Final. subst mid.
      exact (IH (body fd) (State (heap s) (localsInit values)) _ _
        (proj1 (AguaLPendingWorkerGraphCode.closed _ AguaLPendingWorkerGraphCode.checked _ _ Lookup) Go) Body).
    + exact (leaf _ _ _ _ _ _ Stop Call).
  - destruct (bind_ok Run) as [v [_ ErrorCase]]. discriminate ErrorCase.
  - destruct (bind_ok Run) as [value [_ Rest0]]. destruct (bind_ok Rest0) as [j [_ Rest1]].
    destruct (bind_ok Rest1) as [v [_ Result]].
    destruct ((U j / 2 <? Z.of_nat (List.length (words (heap s) (tierA a value))))%Z);
      [|discriminate Result].
    injection Result as Signal Last. subst t.
    exact (frame _ _ (proj1 (AguaLPendingWorkerGraphCode.tier (heap s) a u i e value j v Safe) CLevels)).
Qed.
Theorem sound k : Sound k.
Proof.
  induction k as [|k IH]; [|exact (next _ IH)]. intros c s r t _ Run. discriminate Run.
Qed.
Lemma preserve k c s t o n : AguaLPendingWorkerGraphCode.safe c = true ->
  controlSafeb (W 1) active c = true ->
  step P (exec P k) c s = Ok (Normal,t) ->
  Saved (heap s) o n -> Saved (heap t) o n.
Proof.
  intros Safe Cell Run. refine (transfer (heap s) (heap t) o n _ _).
  - apply (sound (Datatypes.S k) c s Normal t Safe). now rewrite exec_unroll.
  - pose proof (AguaLPendingNameFrame.cell_closed (W 1) (or_introl eq_refl)) as Check.
    exact (step_control_preserved _ _ _ _ Check (exec_control_preserved _ _ _ k Check)
      c s Normal t Cell Run).
Qed.
End AguaLPendingTempReplacementRows.
Print Assumptions AguaLPendingTempReplacementRows.preserve.
