(** A reached zero_push at tier zero uses the empty slot from the
    generated zero_find. Update structural graph invariants directly,
    including on a graph that has already been through scratch reset. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaProbe
  AguaLArenaStoreProbe AguaLArenaNullaryFind AguaLArenaFindReady
  AguaLArenaNullaryInternCode AguaLArenaNullaryInternControl
  AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameStores
  AguaLArenaNameLevelInvariant AguaLArenaLevelStores AguaLArenaLevelPhysical
  AguaLArenaHandle AguaLArenaNullaryPushLogical AguaLArenaLevelGraph
  AguaLArenaLevelGraphAppend AguaLArenaLevelGraphExtension AguaLArenaLevelMetadataPreservation
  AguaLArenaLevelMetadataEquations AguaLArenaZeroCallConstruction
  AguaLArenaZeroLevelStores AguaLArenaZeroPushCallNames
  AguaLPendingLqPath AguaLPendingPinLiteral AguaLPendingGraphState
  AguaLPendingPinTargets AguaCheckerNullaryFind AguaCheckerNullaryPush
  AguaCheckerNullaryIntern AguaCheckerSourceProgram AguaLPendingPinGuarded AguaLPendingPinAnon.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaProbe
  AguaLArenaStoreProbe AguaLArenaNullaryFind AguaLArenaFindReady
  AguaLArenaNullaryInternCode AguaLArenaNullaryInternControl
  AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameStores
  AguaLArenaNameLevelInvariant AguaLArenaLevelStores AguaLArenaLevelPhysical
  AguaLArenaHandle AguaLArenaNullaryPushLogical AguaLArenaLevelGraph
  AguaLArenaLevelGraphAppend AguaLArenaLevelGraphExtension AguaLArenaLevelMetadataPreservation
  AguaLArenaLevelMetadataEquations AguaLArenaZeroCallConstruction
  AguaLArenaZeroLevelStores AguaLArenaZeroPushCallNames
  AguaLPendingLqPath AguaLPendingPinLiteral AguaLPendingGraphState
  AguaLPendingPinTargets.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingPinZero.
Local Notation P := AguaCheckerSourceProgram.

Definition Miss m j d :=
  storeProbe (constructorSchema CZero) m (W 0) (fun _ => true) true (W 0) nullaryHash =
    [W 0;W 0;j;d].
Definition Guard (f:string) m (xs:list word) :=
  f = "zero_push" -> forall tail, xs = W 0 :: tail ->
    exists j d, tail = [j] /\ Miss m j d.

Lemma other f m xs : String.eqb f "zero_push" = false -> Guard f m xs.
Proof.
  intros No Same. subst f. rewrite String.eqb_refl in No. discriminate No.
Qed.
Local Notation Scope := (AguaLPendingPinGuarded.Scope Guard "zero_push").
Local Notation usual := (AguaLPendingPinGuarded.usual Guard "zero_push" other).
Local Notation Bodies := (AguaLPendingPinGuarded.Bodies Guard "zero_push").
Lemma verified : AguaLPendingPinGuarded.checkAll "zero_push" "intern_zero" P = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram invoke exec W U add nullaryHash.

Lemma scratch_stop k s t :
  step P (exec P k) (nullaryScratch "zero_find" "zero_push") s <> Ok (Normal,t).
Proof.
  intro Run.
  destruct (AguaLPendingPinAnon.normal_tail _ _ _ _ _ Run) as [a A].
  destruct (AguaLPendingPinAnon.normal_tail _ _ _ _ _ A) as [b B].
  destruct (AguaLPendingPinAnon.normal_tail _ _ _ _ _ B) as [c C].
  rewrite nullary_return in C. discriminate C.
Qed.

Lemma scratch k s : Scope k (nullaryScratch "zero_find" "zero_push") s.
Proof.
  split; [apply usual;reflexivity|].
  intros a _. split; [apply usual;reflexivity|].
  intros b _. split; [|intros;exact I].
  intros vs Args _ tail Equal. subst vs.
  cbn [evalArgs evalE bind] in Args.
  pose proof (f_equal (fun r => match r with Ok l => hd (W 0) l | Error _ => W 0 end)
    Args) as Bad.
  exact (False_rect _ (AguaLPendingPinAnon.one_ne_zero Bad)).
Qed.

Lemma cold k s :
  Scope k (Ite nullaryOpen (nullaryScratch "zero_find" "zero_push") Skip) s /\
  forall t, step P (exec P k)
    (Ite nullaryOpen (nullaryScratch "zero_find" "zero_push") Skip) s = Ok (Normal,t) ->
    s = t.
Proof.
  split; [exact (conj (scratch k s) I)|].
  intros t Run. cbn [step] in Run.
  destruct (bind_ok Run) as [opened [_ Result]]. destruct opened.
  - exact (False_rect _ (scratch_stop k s t Result)).
  - injection Result as Same. exact Same.
Qed.

Lemma found k s t mid :
  locals s 0 = nullaryHash ->
  step P (exec P k) (nullaryFindCall "zero_find" (W 0)) s = Ok (Normal,mid) ->
  step P (exec P k) (nullaryHit (W 0)) mid = Ok (Normal,t) ->
  exists d, Miss (heap t) (locals t 4) d.
Proof.
  intros Hash Find Hit. cbn [nullaryFindCall step evalArgs evalE bind] in Find.
  rewrite Hash in Find.
  destruct (invoke P (exec P k) "zero_find" [W 0;nullaryHash] s)
    as [[xs next]|err] eqn:Run; cbn [bind] in Find; [|discriminate Find].
  injection Find as Same. subst mid.
  destruct (checker_zero_find_execution _ _ _ _ _ _ Run) as [Probe [Back Full]].
  subst next.
  rewrite Probe in Full. unfold nullaryProbe,probe in Full.
  destruct (AguaLPendingPinAnon.shape _ _ _ _ _ _ _ _ _ _ Full) as [(i & j & d & Yes)|(j & d & No)].
  - unfold nullaryProbe,probe in Probe. rewrite Probe,Yes in Hit. rewrite nullary_hit_one in Hit by reflexivity. discriminate Hit.
  - unfold nullaryProbe,probe in Probe. rewrite Probe,No in Hit. rewrite nullary_hit_zero in Hit by reflexivity.
    injection Hit as Result. subst t. exists d. exact No.
Qed.

Lemma intern k s : Scope k (nullaryInternBody "zero_find" "zero_push") s.
Proof.
  split; [exact I|]. intros start Init. cbn [step evalE bind] in Init.
  injection Init as Same. subst start.
  split; [apply usual;reflexivity|]. intros mid Find.
  split; [apply usual;reflexivity|]. intros ready Hit.
  destruct (found k (setLoc s 0 nullaryHash) ready mid eq_refl Find Hit) as [d Probe].
  destruct (cold k ready) as [Guarded Same]. split; [exact Guarded|].
  intros after Branch. specialize (Same after Branch). subst after.
  split; [|intros;exact I].
  intros vs Args _ tail Eq. subst vs. cbn [evalArgs evalE bind] in Args.
  injection Args as Values. subst tail. exists (locals ready 4),d. exact (conj eq_refl Probe).
Qed.

Lemma bodies : Bodies.
Proof.
  intros f fd k m xs Lookup. destruct (String.eqb f "intern_zero") eqn:E.
  - apply String.eqb_eq in E. subst f. rewrite checker_intern_zero_lookup in Lookup.
    injection Lookup as Same. subst fd. exact (intern k _).
  - exact (usual k _ _ (AguaLPendingPinGuarded.closed _ _ _ verified f fd Lookup E)).
Qed.

Theorem reached fuel initial owner k outputs args s tail :
  site fuel initial owner (Datatypes.S k) (Call outputs "zero_push" args) s ->
  evalArgs args s = Ok (W 0 :: tail) ->
  exists j d, tail = [j] /\ Miss (heap s) j d.
Proof.
  intros Path Args. exact (AguaLPendingPinGuarded.restrict Guard "zero_push" other _ _ _ _ _ _ bodies Path _ Args eq_refl tail eq_refl).
Qed.

Theorem target fuel initial owner k outputs args s tail replies t y :
  site fuel initial owner (Datatypes.S k) (Call outputs "zero_push" args) s ->
  evalArgs args s = Ok (W 0 :: tail) ->
  invoke P (exec P k) "zero_push" (W 0 :: tail) s = Ok (replies,t) ->
  Observed y (heap s) -> Closed y -> Target CZero y (heap t).
Proof.
  intros Path Args Run [Before _] Off.
  destruct (reached _ _ _ _ _ _ _ _ Path Args) as (j & d & Same & Probe). subst tail.
  pose proof (invariant_levels _ _ _ Before) as Stores.
  pose proof (invariant_graph _ _ _ Before) as Good.
  pose proof (proj1 Stores) as Store. unfold Closed in Off. rewrite Off in Store.
  pose proof Store as [_ [_ [Persistent [_ [Layout0 _]]]]].
  assert (Tier : U (W 0) < 2) by (rewrite U_W; reflexivity).
  pose proof (zero_call_protected P "zero_push" k checker_zero_push_growth s (W 0)
    j d replies t _ Tier Persistent Layout0 Probe checker_zero_push_lookup Run) as Frame.
  destruct (nullary_push_persistent unit word LevelKind (constructorSchema CZero)
    tt P "zero_push" k checker_zero_push_growth s
    (zeroRows (persistentLevels (lg y))) (zeroRows (scratchLevels (lg y))) j d replies t (W 0)
    ltac:(intros [];reflexivity) (constructor_schema_wf CZero) eq_refl
    Store Probe checker_zero_push_lookup Run) as [_ [_ Post]].
  exists (zeroAfter (lg y) false). split.
  - apply (zero_after_level_stores _ _ _ _ Frame Stores). rewrite Off. exact Post.
  - split.
    + exact (append_level_graph_invariant (lg y) false NodeZero
        (decode (makeHandle (constructorSchema CZero) (W 0) (W 0))) Good I).
    + apply level_graph_views_extend. unfold zeroAfter. apply append_level_graph_extend.
      exact (proj1 Good).
Qed.
End AguaLPendingPinZero.
Print Assumptions AguaLPendingPinZero.verified AguaLPendingPinZero.bodies
  AguaLPendingPinZero.reached AguaLPendingPinZero.target.
