(** On entry the active cursor is exactly the start of the high physical
    pool. The low tier contains old live pool slices. Later calls may
    write anywhere in the high array. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLBceState
  AguaLBcePostContract AguaLBcePost AguaLArenaMemory AguaLArenaWriteRecord
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaSchemaArrays AguaLArenaSlots AguaLArenaPool
  AguaLArenaPoolAddress AguaLArenaPoolPrefix AguaLArenaUniverseListPoolBounded
  AguaLArenaScratchResetCode AguaLArenaScratchResetMemory AguaLArenaScratchResetPoolAccess
  AguaLArenaScratchResetPoolLaws AguaLPendingGraphBoundary AguaLPendingPersistentSyntax
  AguaLPendingWorkerLeaves AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLBceState
  AguaLBcePostContract AguaLBcePost AguaLArenaMemory AguaLArenaWriteRecord
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaSchemaArrays AguaLArenaSlots AguaLArenaPool
  AguaLArenaPoolAddress AguaLArenaPoolPrefix AguaLArenaUniverseListPoolBounded
  AguaLArenaScratchResetCode AguaLArenaScratchResetMemory AguaLArenaScratchResetPoolAccess
  AguaLArenaScratchResetPoolLaws AguaLPendingPersistentSyntax AguaLPendingWorkerLeaves.
Open Scope Z_scope.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLPendingScratchPool.
Local Notation P := AguaCheckerSourceProgram.
Definition capacity m := Z.of_nat (List.length (words m (Tiered 0 true))).
Definition High m := poolTier (poolTop m) = W 1 /\ U (poolIndex (poolTop m)) <= capacity m.
Definition Upper m := Z.of_nat (List.length (words m (Tiered 0 true))) < 1099511627776.
Definition Keeps m t := Upper m -> High m ->
  Upper t /\ High t /\ words t (tier0 0) = words m (tier0 0).
Definition Low m c j k := forall i,
  U i < U (count (constructorSchema c) m (W 0)) ->
  U (field (constructorSchema c) m (W 0) i (W j)) +
  U (field (constructorSchema c) m (W 0) i (W k)) <= 1099511627776.
Definition Ready m := Upper m /\ Low m CStr 1 2 /\ Low m CLevels 0 1 /\ Low m CLit 1 2.

Local Opaque AguaCheckerSourceProgram.
Lemma capacity_call k f args s vs t :
  invoke P (exec P k) f args s = Ok (vs,t) -> capacity (heap t) = capacity (heap s).
Proof.
  intro Run. unfold capacity.
  rewrite (proj2 (proj2 (@invoke_sizes P (exec P k) _ _ _ _ _ (@fsound_exec P k) Run)) (Tiered 0 true)).
  reflexivity.
Qed.
Lemma size k f args s vs t :
  invoke P (exec P k) f args s = Ok (vs,t) -> Upper (heap s) -> Upper (heap t).
Proof.
  intros Run UBound. unfold Upper.
  rewrite (proj2 (proj2 (@invoke_sizes P (exec P k) _ _ _ _ _ (@fsound_exec P k) Run)) _).
  exact UBound.
Qed.
Lemma start k s vs t : invoke P (exec P k) "scratch_enter" [] s = Ok (vs,t) ->
  poolTop (heap t) = scratchPoolBase.
Proof.
  intro Run. destruct (AguaLPendingGraphBoundary.entry _ _ _ _ Run) as [Ctl F].
  unfold poolTop. rewrite (AguaLPendingGraphBoundary.control _ _ F (W 0)
    (AguaLPendingGraphBoundary.low (W 0) eq_refl)).
  unfold scratchResetMemory,scratchTailMemory,scratchTopMemory.
  rewrite read_word_set64,tier_eq_refl,X64Words.eqb_refl.
  assert (Room : bound (W 0)
      (words (scratchSavedMemory (scratchMemoryA (scratchPreMemory (heap s)) (W 1))) (tier0 1)) = true).
  { unfold scratchSavedMemory.
    destruct (X64Words.eqb _ _); unfold bound; try rewrite size_set64;
      rewrite scratch_memory_a_sizes,scratch_pre_sizes; exact (scratch_ctl62_top_room _ Ctl). }
  rewrite Room. reflexivity.
Qed.
Lemma high k s vs t : invoke P (exec P k) "scratch_enter" [] s = Ok (vs,t) ->
  High (heap t).
Proof.
  intro Run. unfold High. rewrite (start _ _ _ _ Run). split; [reflexivity|].
  change (0 <= capacity (heap t)). unfold capacity. lia.
Qed.

Lemma chain m t u : Keeps m t -> Keeps t u -> Keeps m u.
Proof.
  intros A B Small Hot. destruct (A Small Hot) as [S [H Low1]].
  destruct (B S H) as [S' [H' Low2]]. exact (conj S' (conj H' (eq_trans Low2 Low1))).
Qed.
Lemma refl m : Keeps m m.
Proof. intros S H. exact (conj S (conj H eq_refl)). Qed.
Lemma same m t :
  poolTop t = poolTop m -> (forall a, arr a = 0%nat -> words t a = words m a) -> Keeps m t.
Proof.
  intros Top Arrays S H. unfold High,capacity,Upper. rewrite Top,(Arrays (Tiered 0 true) eq_refl).
  exact (conj S (conj H (Arrays (tier0 0) eq_refl))).
Qed.
Lemma commit m n :
  U (poolIndex (poolTop m)) + U n <= capacity m ->
  Keeps m (set64 m (tier0 1) (W 0) (add (poolTop m) n)).
Proof.
  intros Fits S H. split.
  - unfold Upper. rewrite size_set64. exact S.
  - split.
    + assert (Bound : U (poolIndex (poolTop m)) + U n < 1099511627776).
      { change (capacity m < 1099511627776) in S. lia. }
      assert (New : poolTop (set64 m (tier0 1) (W 0) (add (poolTop m) n)) =
                    if bound (W 0) (words m (tier0 1)) then add (poolTop m) n else poolTop m).
      { unfold poolTop. rewrite read_word_set64,tier_eq_refl,X64Words.eqb_refl. reflexivity. }
      unfold High. rewrite New. unfold capacity. rewrite size_set64.
      destruct (bound (W 0) (words m (tier0 1))); [|exact H].
      rewrite (pool_slice_tier _ _ Bound),(pool_slice_index _ _ Bound).
      split; [exact (proj1 H)|]. rewrite add_unsigned,Z.mod_small; [exact Fits|].
      pose proof (U_range n). pose proof (pool_index_bound (poolTop m)). unfold wordModulus. lia.
    + apply words_set64_other. discriminate.
Qed.
Local Lemma single_high m i v :
  High m -> U (poolIndex (poolTop m)) < capacity m ->
  Keeps m (set64 (set64 m (Tiered 0 true) i v)
    (tier0 1) (W 0) (add (poolTop m) (W 1))).
Proof.
  intros Hot Room S H.
  set (mid := set64 m (Tiered 0 true) i v).
  assert (Top : poolTop mid = poolTop m) by
    (unfold poolTop,mid;apply read_word_set64_other;discriminate).
  assert (Sz : Upper mid) by (unfold Upper,mid;rewrite size_set64;exact S).
  assert (Cap : capacity mid = capacity m) by (unfold capacity,mid;rewrite size_set64;reflexivity).
  assert (HighMid : High mid) by (unfold High;rewrite Top,Cap;exact H).
  assert (Fits : U (poolIndex (poolTop mid)) + U (W 1) <= capacity mid).
  { rewrite Top,Cap,one_unsigned. lia. }
  pose proof (commit mid (W 1) Fits Sz HighMid) as More.
  rewrite Top in More. destruct More as [A [B C]]. split; [exact A|].
  split; [exact B|]. rewrite C. unfold mid. apply words_set64_other. discriminate.
Qed.

Local Lemma single_at m i v u :
  u = W 1 -> High m -> bound i (words m (tierA 0 u)) = true ->
  i = poolIndex (poolTop m) ->
  Keeps m (set64 (set64 m (tierA 0 u) i v)
    (tier0 1) (W 0) (add (poolTop m) (W 1))).
Proof.
  intros Tier Hot Room Equal. subst u.
  apply (single_high m i v Hot). unfold bound in Room. apply Z.ltb_lt in Room.
  rewrite <- Equal. exact Room.
Qed.

Lemma single m i v : High m ->
  bound i (words m (tierA 0 (poolTier (poolTop m)))) = true ->
  i = poolIndex (poolTop m) ->
  Keeps m (set64 (set64 m (tierA 0 (poolTier (poolTop m))) i v)
    (tier0 1) (W 0) (add (poolTop m) (W 1))).
Proof. intros Hot. exact (single_at m i v _ (proj1 Hot) Hot). Qed.

Lemma prefix m t : words t (tier0 0) = words m (tier0 0) ->
  PoolPrefixAgree m t scratchPoolBase.
Proof.
  intros Same address Inside. change (U address < 1099511627776) in Inside.
  apply (proj2 (scratch_pool_low_iff _)) in Inside. apply X64Words.eqb_spec in Inside.
  unfold poolRead,readWord. rewrite Inside. change (tierA 0 (W 0)) with (tier0 0). now rewrite Same.
Qed.
Lemma slices m t : Ready m -> High m -> Keeps m t -> PoolSlices m t.
Proof.
  intros [Small [Names [Lists Lits]]] Hot Keep.
  pose proof (prefix _ _ (proj2 (proj2 (Keep Small Hot)))) as Pre.
  split; [|split]; intros i Live; apply (pool_words_prefix _ _ _ _ _ Pre).
  - exact (Names _ Live).
  - exact (Lists _ Live).
  - exact (Lits _ Live).
Qed.
End AguaLPendingScratchPool.
Print Assumptions AguaLPendingScratchPool.start AguaLPendingScratchPool.single
  AguaLPendingScratchPool.slices.
