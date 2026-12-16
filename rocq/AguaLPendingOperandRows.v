(** A live literal operand can be retained across a second call to whnf.
    Only the row and its two fields are tracked here. Its numeric bound
    is recovered later in the current heap. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState AguaLArenaMemory
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
  AguaLArenaPool AguaLArenaPoolAddress AguaLPendingScratchPool
  AguaCheckerSourceProgram AguaLPendingWorkerGraphCode AguaLPendingWorkerPoolRows
  AguaLPendingWorkerPushRows AguaLPendingPinFootprint AguaLPendingWorkerInternerFrame
  AguaLPendingWorkerPoolPayload AguaLPendingHighRows.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState AguaLArenaMemory
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
  AguaLArenaPool AguaLArenaPoolAddress AguaLPendingScratchPool.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingOperandRows.
Local Notation P := AguaCheckerSourceProgram.

Module G := AguaLPendingWorkerGraphCode.
Module R := AguaLPendingWorkerPushRows.
Module H := AguaLPendingWorkerPoolPayload.
Module A := AguaLPendingWorkerPoolRows.
Module J := AguaLPendingWorkerInternerFrame.
Module F := AguaLPendingPinFootprint.
Local Opaque AguaCheckerSourceProgram set64 U W.

Definition Saved m o n := 0 < U n ->
  exists u i, U u < 2 /\ U i < U (count (constructorSchema CLit) m u) /\
    field (constructorSchema CLit) m u i (W 1) = o /\
    field (constructorSchema CLit) m u i (W 2) = n.

Lemma low_top m : High m -> 1099511627776 <= U (poolTop m).
Proof.
  intros [Tier _]. pose proof (pool_tier_unsigned (poolTop m)) as E.
  rewrite Tier in E. change (1 = U (poolTop m) / 1099511627776) in E.
  pose proof (Z.div_mod (U (poolTop m)) 1099511627776 ltac:(lia)).
  pose proof (Z.mod_pos_bound (U (poolTop m)) 1099511627776 ltac:(lia)). lia.
Qed.
Lemma recover m o n : Ready m -> High m -> H.Bounded m -> Saved m o n ->
  AguaLPendingHighRows.Inside m o n.
Proof.
  intros [_ [_ [_ Low]]] Hot [_ UpperLit] Row Pos.
  destruct (Row Pos) as (u & i & Small & Live & Off & Len).
  destruct (tier_small_cases _ Small) as [->| ->].
  - rewrite <- Off, <- Len. exact (Z.le_trans _ _ _ (Low i Live) (low_top _ Hot)).
  - rewrite <- Off, <- Len. apply (UpperLit i Live). now rewrite Len.
Qed.
Definition Old m t := forall u, U u < 2 -> R.Before CLit m t u.
Lemma transfer m t o n : Old m t -> Saved m o n -> Saved t o n.
Proof.
  intros Keep Row Pos. destruct (Row Pos) as (u & i & Small & Live & Off & Len).
  destruct (Keep u Small) as [Count Read].
  exists u,i. split; [exact Small|]. split; [exact (Z.lt_le_trans _ _ _ Live Count)|].
  split.
  - exact (eq_trans (Read i Live (W 1) eq_refl) Off).
  - exact (eq_trans (Read i Live (W 2) eq_refl) Len).
Qed.
Lemma refl m : Old m m.
Proof. exact (proj1 (A.refl _) CLit). Qed.
Lemma trans m t v : Old m t -> Old t v -> Old m v.
Proof.
  intros First Last u Small. destruct (First u Small) as [N Read].
  destruct (Last u Small) as [N' Read']. split; [exact (Z.le_trans _ _ _ N N')|].
  intros i Live f Width.
  exact (eq_trans (Read' i (Z.lt_le_trans _ _ _ Live N) f Width) (Read i Live f Width)).
Qed.
Lemma frame m t : StoreReadFrame (constructorSchema CLit) m t -> Old m t.
Proof.
  intros Frame u Small. exact (proj1 (R.same CLit m t u []
    (read_frame_count _ _ _ Frame _ Small) (fun i j => read_framed_field _ _ _ _ _ _ Frame))).
Qed.
Lemma leaf k f vs s replies t : G.leaf f = true ->
  invoke P (exec P k) f vs s = Ok (replies,t) -> Old (heap s) (heap t).
Proof.
  intros Good Call. unfold G.leaf in Good. apply orb_true_iff in Good as [Intern|Pool].
  - destruct (J.cover _ Intern) as [c [Valid Name]]. subst f.
    destruct (F.cases c CLit) as [Lit|Diff].
    + subst c. exact (proj1 (A.call k "intern_lit" _ _ _ _ (A.sound k) eq_refl Call) CLit).
    + exact (frame _ _ (F.other _ _ _ _ (J.frame _ _ _ _ _ _ Valid Call) Diff)).
  - exact (proj1 (A.rows _ _ _ _ _ _ Pool Call) CLit).
Qed.

Definition Sound n := forall c s r t, G.safe c = true ->
  exec P n c s = Ok (r,t) -> Old (heap s) (heap t).
Lemma next k : Sound k -> Sound (Datatypes.S k).
Proof.
  intros IH c. induction c as
    [|x e|a i e|a i e|c IHc d IHd|b c IHc d IHd|b c IHc|
     |es|xs f args|e|g e|a tier j e|dest di source si n|dest di source si n|
     x source j e classes|a u i e];
    intros s r t Safe Run;
    rewrite exec_unroll in Run; cbn [G.safe] in Safe; try discriminate Safe; cbn [step] in Run.
  - injection Run as Signal Last. subst t. apply refl.
  - destruct (bind_ok Run) as [v [_ Result]]. injection Result as Signal Last.
    subst t. apply refl.
  - destruct (bind_ok Run) as [j [Index Rest]]. destruct (bind_ok Rest) as [v [_ Result]].
    destruct (bound j (words (heap s) (tier0 a))); [|discriminate Result].
    injection Result as Signal Last. subst t.
    exact (frame _ _ (proj1 (G.plain s a i e j v Safe Index) CLit)).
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
        (proj1 (G.closed _ G.checked _ _ Lookup) Go) Body).
    + exact (leaf _ _ _ _ _ _ Stop Call).
  - destruct (bind_ok Run) as [v [_ ErrorCase]]. discriminate ErrorCase.
  - destruct (bind_ok Run) as [value [_ Rest0]]. destruct (bind_ok Rest0) as [j [_ Rest1]].
    destruct (bind_ok Rest1) as [v [_ Result]].
    destruct ((U j / 2 <? Z.of_nat (List.length (words (heap s) (tierA a value))))%Z);
      [|discriminate Result].
    injection Result as Signal Last. subst t.
    exact (frame _ _ (proj1 (G.tier (heap s) a u i e value j v Safe) CLit)).
Qed.
Theorem sound k : Sound k.
Proof.
  induction k as [|k IH]; [|exact (next _ IH)]. intros c s r t _ Run. discriminate Run.
Qed.
Lemma whnf k vs m replies t :
  run P k "whnf" vs m = Ok (replies,t) -> Old m t.
Proof.
  intro Run. unfold run in Run.
  destruct (bind_ok Run) as [[values mid] [Call Ret]].
  injection Ret as Rs Final. subst t.
  unfold invoke in Call. destruct (lookup P "whnf") as [fd|] eqn:Lookup; [|discriminate].
  destruct (bind_ok Call) as [[flag last] [Body Done]]. injection Done as Values Last. subst mid.
  exact (sound k _ (State m (localsInit vs)) _ _
    (proj1 (G.closed _ G.checked _ _ Lookup) (proj2 G.roots)) Body).
Qed.
End AguaLPendingOperandRows.
