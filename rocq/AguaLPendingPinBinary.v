(** The generated max/imax routines perform the persistent lookup
    unconditionally after the packed-key guard. Its real miss determines
    the subsequent slot. Only the two referenced level views are needed
    for the structural graph update. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaGrowHash AguaLArenaKeyedProbe AguaLArenaHandleTagTable
  AguaLArenaLevelGraph AguaLArenaLevelGraphAppend AguaLArenaLevelGraphExtension
  AguaLArenaLevelGraphClosed AguaLArenaLevelMetadataPreservation
  AguaLArenaLevelPhysicalAppend AguaLArenaLevelStores AguaLArenaNameLevelInvariant
  AguaLPendingGraphState AguaLPendingPinLiteral AguaLPendingPinTargets AguaLPendingPinGuarded
  AguaLBceLoads AguaLArenaProbe AguaLArenaFindRenaming AguaLArenaKeyedFindCall
  AguaLArenaPackKey AguaLArenaPackedInternCode AguaLArenaPackedInternControl
  AguaLArenaPackedInternPrepare AguaLArenaPairLevelInternCode
  AguaLArenaPairColumnPushInvoke AguaLArenaPairColumnCallFrame
  AguaLArenaLevelDenotationBounds AguaLArenaColumnPackedRelation
  AguaLArenaBinaryLevelObservation AguaLArenaBinaryCallConstruction
  AguaLArenaBinaryLevelStores AguaLPendingPinAnon AguaLPendingPinPushes
  AguaCheckerSourceProgram AguaLPendingLevelMax AguaLPendingLevelIMax.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaGrowHash AguaLArenaKeyedProbe AguaLArenaHandleTagTable
  AguaLArenaLevelGraph AguaLArenaLevelGraphAppend AguaLArenaLevelGraphExtension
  AguaLArenaLevelGraphClosed AguaLArenaLevelMetadataPreservation
  AguaLArenaLevelPhysicalAppend AguaLArenaLevelStores AguaLArenaNameLevelInvariant
  AguaLPendingGraphState AguaLPendingPinLiteral AguaLPendingPinTargets AguaLPendingPinGuarded
  AguaLBceLoads AguaLArenaProbe AguaLArenaFindRenaming AguaLArenaKeyedFindCall
  AguaLArenaPackKey AguaLArenaPackedInternCode AguaLArenaPackedInternControl
  AguaLArenaPackedInternPrepare AguaLArenaPairLevelInternCode
  AguaLArenaPairColumnPushInvoke AguaLArenaPairColumnCallFrame
  AguaLArenaLevelDenotationBounds AguaLArenaColumnPackedRelation
  AguaLArenaBinaryLevelObservation AguaLArenaBinaryCallConstruction
  AguaLArenaBinaryLevelStores AguaLPendingPinPushes.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingPinBinary.
Local Notation P := AguaCheckerSourceProgram.

Lemma max_verified : checkAll "max_push" "intern_max" P = true.
Proof. vm_compute. reflexivity. Qed.
Lemma imax_verified : checkAll "imax_push" "intern_imax" P = true.
Proof. vm_compute. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram invoke exec W U add.

Definition Miss sa m a b j d :=
  keyedProbe sa m (W 0) (fnvPair a b) (packKey a b) = [W 0;W 0;j;d].

Section Pair.
Variables (sa : nat) (findName pushName : string).
Definition Guard (f:string) m (xs:list word) :=
  f = pushName -> forall tail, xs = W 0 :: tail ->
    exists a b j d, tail = [a;b;j] /\ Miss sa m a b j d.
Lemma other : forall f m vs, String.eqb f pushName = false -> Guard f m vs.
Proof. intros f m vs No Same. subst f. rewrite String.eqb_refl in No. discriminate No. Qed.

Lemma scratch_stop k s t sb :
  step P (exec P k) (packedScratch findName pushName sb) s <> Ok (Normal,t).
Proof.
  intro Run.
  destruct (AguaLPendingPinAnon.normal_tail _ _ _ _ _ Run) as [a A].
  destruct (AguaLPendingPinAnon.normal_tail _ _ _ _ _ A) as [b B].
  destruct (AguaLPendingPinAnon.normal_tail _ _ _ _ _ B) as [c C].
  rewrite packed_return in C. discriminate C.
Qed.

Lemma scratch k s sb :
  String.eqb findName pushName = false ->
  Scope Guard pushName k (packedScratch findName pushName sb) s.
Proof.
  intro Ne.
  split; [apply (usual Guard pushName other);exact (f_equal negb Ne)|].
  intros a _. split; [apply (usual Guard pushName other);reflexivity|].
  intros b _. split; [|intros;exact I].
  intros vs Args _ tail Equal. subst vs.
  cbn [evalArgs evalE bind] in Args.
  pose proof (f_equal (fun r => match r with Ok l => hd (W 0) l | Error _ => W 0 end)
    Args) as Bad.
  exact (False_rect _ (AguaLPendingPinAnon.one_ne_zero Bad)).
Qed.

Lemma cold k s sb :
  String.eqb findName pushName = false ->
  Scope Guard pushName k (Ite packedOpen (packedScratch findName pushName sb) Skip) s /\
  forall t, step P (exec P k)
    (Ite packedOpen (packedScratch findName pushName sb) Skip) s = Ok (Normal,t) ->
    s = t.
Proof.
  intro Ne. split; [exact (conj (scratch k s sb Ne) I)|].
  intros t Run. cbn [step] in Run.
  destruct (bind_ok Run) as [opened [_ Result]]. destruct opened.
  - exact (False_rect _ (scratch_stop k s t sb Result)).
  - injection Result as Same. exact Same.
Qed.

Lemma found k s t mid pb :
  lookup P findName = Some (exactKeyedFind sa 2) ->
  locals s 2 = fnvPair (locals s 0) (locals s 1) ->
  step P (exec P k) (packedFindCall findName (W 0)) s = Ok (Normal,mid) ->
  step P (exec P k) (packedHit pb) mid = Ok (Normal,t) ->
  exists d, Miss sa (heap t) (locals t 0) (locals t 1) (locals t 6) d.
Proof.
  intros Lookup Hash Find Hit. cbn [packedFindCall step evalArgs evalE bind] in Find.
  rewrite Hash in Find.
  destruct (invoke P (exec P k) findName [W 0;locals s 0;locals s 1;fnvPair (locals s 0) (locals s 1)] s)
    as [[xs next]|err] eqn:Run; cbn [bind] in Find; [|discriminate Find].
  injection Find as Same. subst mid.
  destruct (keyed_find_invoke P findName sa 2 k s (W 0) [locals s 0;locals s 1]
    (fnvPair (locals s 0) (locals s 1)) xs next eq_refl Lookup Run) as [Probe [Back Full]].
  subst next.
  rewrite Probe in Full. unfold keyedProbe,probe in Full.
  destruct (AguaLPendingPinAnon.shape _ _ _ _ _ _ _ _ _ _ Full)
    as [(i & j & d & Yes)|(j & d & No)].
  - unfold keyedProbe,probe in Probe. rewrite Probe,Yes in Hit.
    rewrite packed_hit_one in Hit by reflexivity. discriminate Hit.
  - unfold keyedProbe,probe in Probe. rewrite Probe,No in Hit.
    rewrite packed_hit_zero in Hit by reflexivity.
    injection Hit as Result. subst t. exists d. exact No.
Qed.

Lemma intern k s pb sb :
  String.eqb findName pushName = false ->
  lookup P findName = Some (exactKeyedFind sa 2) ->
  Scope Guard pushName k (pairLevelInternBody findName pushName pb sb) s.
Proof.
  intros Ne Lookup. split; [exact I|]. intros start Init.
  change (Ok (Normal,setLoc s 2 (fnvPair (locals s 0) (locals s 1))) = Ok (Normal,start)) in Init.
  injection Init as Same. subst start.
  split; [apply (usual Guard pushName other);reflexivity|].
  intros next Check. destruct (packed_guard_success _ _ _ _ _ Check) as [_ [Back _]].
  subst next.
  split; [apply (usual Guard pushName other); exact (f_equal negb Ne)|]. intros mid Find.
  split; [apply (usual Guard pushName other);reflexivity|]. intros ready Hit.
  destruct (found k (setLoc s 2 (fnvPair (locals s 0) (locals s 1))) ready mid pb Lookup eq_refl Find Hit)
    as [d Probe].
  destruct (cold k ready sb Ne) as [Guarded Eq]. split; [exact Guarded|].
  intros after Branch. specialize (Eq after Branch). subst after.
  split; [|intros;exact I].
  intros vs Args _ tail E. subst vs. cbn [evalArgs evalE bind] in Args.
  injection Args as Values. subst tail.
  exists (locals ready 0),(locals ready 1),(locals ready 6),d. exact (conj eq_refl Probe).
Qed.

Theorem reached_by caller pb sb fuel initial owner k outputs args s tail :
  checkAll pushName caller P = true ->
  String.eqb findName pushName = false ->
  lookup P caller = Some (exactPairLevelIntern findName pushName pb sb) ->
  lookup P findName = Some (exactKeyedFind sa 2) ->
  site fuel initial owner (Datatypes.S k) (Call outputs pushName args) s ->
  evalArgs args s = Ok (W 0 :: tail) ->
  exists a b j d, tail = [a;b;j] /\ Miss sa (heap s) a b j d.
Proof.
  intros Checked Ne Code Find Path Args.
  assert (All : Bodies Guard pushName).
  { intros f fd n m xs Lookup. destruct (String.eqb f caller) eqn:E.
    - apply String.eqb_eq in E. subst f. rewrite Code in Lookup.
      injection Lookup as Same. subst fd. exact (intern n _ pb sb Ne Find).
    - exact (usual Guard pushName other n (body fd) _
        (closed pushName caller P Checked f fd Lookup E)). }
  exact (restrict Guard pushName other _ _ _ _ _ _ All Path _ Args eq_refl tail eq_refl).
Qed.
End Pair.

Theorem reached imax fuel initial owner k outputs args s tail :
  site fuel initial owner (Datatypes.S k)
    (Call outputs (procedure (binaryConstructor imax)) args) s ->
  evalArgs args s = Ok (W 0 :: tail) ->
  exists a b j d, tail = [a;b;j] /\
    Miss (slotArray (constructorSchema (binaryConstructor imax))) (heap s) a b j d.
Proof.
  destruct imax.
  - exact (reached_by 13 "imax_find" "imax_push" "intern_imax" (W 201326592) (W 2348810240)
      fuel initial owner k outputs args s tail imax_verified eq_refl
      AguaLPendingLevelIMax.intern_code AguaLPendingLevelIMax.find_code).
  - exact (reached_by 11 "max_find" "max_push" "intern_max" (W 134217728) (W 2281701376)
      fuel initial owner k outputs args s tail max_verified eq_refl
      AguaLPendingLevelMax.intern_code AguaLPendingLevelMax.find_code).
Qed.

Lemma push_code imax : lookup P (procedure (binaryConstructor imax)) =
  Some (completePairColumnPush (constructorSchema (binaryConstructor imax))
    (binaryColumn imax) arenaTagTable).
Proof.
  destruct imax.
  - exact AguaLPendingLevelIMax.push_code.
  - exact AguaLPendingLevelMax.push_code.
Qed.

Lemma stored graph m imax :
  LevelStores graph m -> levelScratchOpen graph = false ->
  PackedColumnStore word LevelKind (constructorSchema (binaryConstructor imax))
    (binaryColumn imax) (W 0) (fun x=>x) fnvPair m false
    (binaryRows (persistentLevels graph) imax) (binaryRows (scratchLevels graph) imax).
Proof.
  intros [_ [_ [Max [IMax _]]]] Mode. rewrite Mode in Max,IMax.
  destruct imax; [exact IMax|exact Max].
Qed.

Theorem target imax fuel initial owner k outputs args s tail replies t y :
  site fuel initial owner (Datatypes.S k)
    (Call outputs (procedure (binaryConstructor imax)) args) s ->
  evalArgs args s = Ok (W 0 :: tail) ->
  invoke P (exec P k) (procedure (binaryConstructor imax)) (W 0 :: tail) s = Ok (replies,t) ->
  Observed y (heap s) -> Closed y ->
  (forall a b j, tail = [a;b;j] -> LevelPresent (lg y) a /\ LevelPresent (lg y) b) ->
  Target (binaryConstructor imax) y (heap t).
Proof.
  intros Path Args Run [Before _] Off Children.
  destruct (reached imax _ _ _ _ _ _ _ _ Path Args) as (a & b & j & d & Same & Probe).
  destruct (Children a b j Same) as [A B]. subst tail.
  pose proof (invariant_levels _ _ _ Before) as Stores.
  pose proof (invariant_graph _ _ _ Before) as Graph.
  pose proof (stored (lg y) (heap s) imax Stores Off) as Store.
  pose proof (push_code imax) as Push.
  destruct (pair_column_push_persistent P (procedure (binaryConstructor imax)) k LevelKind
    (constructorSchema (binaryConstructor imax)) (binaryColumn imax) arenaTagTable
    s a b j d replies t (binaryRows (persistentLevels (lg y)) imax)
    (binaryRows (scratchLevels (lg y)) imax)
    (constructor_schema_wf (binaryConstructor imax)) ltac:(destruct imax;reflexivity)
    (level_present_bound _ _ A) (level_present_bound _ _ B)
    ltac:(destruct imax;discriminate) ltac:(destruct imax;discriminate)
    ltac:(destruct imax;discriminate) Store Probe Push Run) as [_ [_ Post]].
  destruct (pair_column_call_frame P (procedure (binaryConstructor imax)) k
    (constructorSchema (binaryConstructor imax)) (binaryColumn imax) arenaTagTable
    s (W 0) a b j d replies t (constructor_schema_wf (binaryConstructor imax))
    ltac:(destruct imax;reflexivity) ltac:(destruct imax;discriminate)
    ltac:(destruct imax;discriminate) ltac:(destruct imax;discriminate) eq_refl
    (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 Store)))))) Probe Push Run) as [_ Frame].
  assert (Kind : constructorKind (binaryConstructor imax) = LevelKind)
    by (destruct imax;reflexivity).
  unfold Target. rewrite Kind.
  exists (binaryAfter (lg y) (heap s) imax false a b). split.
  - apply (binary_after_level_stores (lg y) (heap s) (heap t) imax false (W 0) a b j
      eq_refl Stores Frame).
    unfold Closed in Off. rewrite Off. destruct imax; exact Post.
  - split.
    + unfold binaryAfter. rewrite <-(binary_physical_metadata arenaTagTable (heap s) imax a b).
      refine (physical_append_level_invariant (lg y) (heap s) false (binaryNode imax a b)
        _ Graph (level_stores_observed _ _ Stores) _).
      destruct imax; exact (conj A B).
    + unfold binaryAfter. apply level_graph_views_extend.
      apply append_level_graph_extend. exact (proj1 Graph).
Qed.
End AguaLPendingPinBinary.
Print Assumptions AguaLPendingPinBinary.max_verified AguaLPendingPinBinary.imax_verified
  AguaLPendingPinBinary.reached AguaLPendingPinBinary.target.
