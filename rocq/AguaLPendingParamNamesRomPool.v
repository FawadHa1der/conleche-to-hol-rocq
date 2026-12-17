(** Resources for an entire recursive rom_name call. The
    ROM byte copy appends to a checked slice. Interning the newly
    copied string preserves the bounds of all live name rows. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame AguaCheckerSourceProgram
  X64CompilerBin AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace
  AguaLPendingSliceHandoff AguaLPendingPinReadLevel AguaLPendingExprRows
  AguaLPendingMissScope AguaLPendingKeyValues AguaLPendingParamStartChain
  AguaLArenaPool AguaLArenaPoolAddress AguaLArenaNameStores
  AguaLArenaNameMemorySyntax AguaLArenaNamePoolBounded AguaLArenaStringInvokePool
  AguaLArenaExtraConstructorFrame AguaLFrontPoolRoom AguaLFrontStrPutPool
  AguaLFrontPoolFinish AguaLFrontStringNameFrame AguaLRomPoolMemory AguaLRomPutExecution
  AguaLPendingPinPool AguaLPendingPinFootprint AguaLPendingPromoteNames
  AguaLPendingParamNamesIntern AguaLPendingParamNamesFrame
  AguaCheckerStringRead AguaCheckerStringFind AguaCheckerStringPush AguaCheckerStringIntern.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
  X64CompilerBin AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace
  AguaLPendingSliceHandoff AguaLPendingParamStartChain
  AguaLArenaPool AguaLArenaPoolAddress AguaLArenaNameStores AguaLArenaNameMemorySyntax
  AguaLArenaNamePoolBounded AguaLArenaStringInvokePool AguaLArenaExtraConstructorFrame
  AguaLFrontPoolRoom AguaLFrontStrPutPool AguaLFrontPoolFinish AguaLFrontStringNameFrame
  AguaLRomPoolMemory AguaLRomPutExecution AguaLPendingPromoteNames.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingParamNamesRomPool.
Local Notation P := AguaCheckerSourceProgram.
Local Notation Named := AguaLPendingKeyValues.Named.

Definition Ready m := PoolOK m /\ NamePoolBounded m /\ AguaLPendingParamNamesIntern.Stores m.
Definition RomResult m h := Ready m /\ Named m h.
Local Opaque AguaCheckerSourceProgram exec invoke W U poolTop poolIndex poolTier add.
Lemma keep_resources c k args s vs t :
  invoke P (exec P k) (main c) args s = Ok (vs,t) ->
  Ready (heap s) -> AguaLPendingParamNamesIntern.Stores (heap t) ->
  (c = Text -> NamePoolBounded (heap t)) -> Ready (heap t).
Proof.
  intros Run [OK [Names Start]] After StringCase.
  pose proof (AguaLPendingPromoteNames.frame c k args s vs t Run) as F.
  pose proof (AguaLPendingPinFootprint.arrays _ _ _ F) as Pool.
  pose proof (AguaLPendingPinFootprint.top _ _ _ F) as Top.
  assert (Low : words (heap t) (tier0 0) = words (heap s) (tier0 0)) by exact (Pool (W 0)).
  assert (High : words (heap t) (Tiered 0 true) = words (heap s) (Tiered 0 true)) by exact (Pool (W 1)).
  split; [|split;[|exact After]].
  - unfold PoolOK,poolCapacity.
    rewrite Top,(AguaLPendingPinFootprint.saved _ _ _ F),(extra_control_size _ _ _ _ F),Low,High,Pool.
    exact OK.
  - destruct (AguaLPendingPinFootprint.cases (nameTag c) CStr) as [Same|Different].
    + apply StringCase. destruct c;try discriminate;reflexivity.
    + pose proof (AguaLPendingPinFootprint.other _ _ _ _ F Different) as R.
      intros u i Tier Index. rewrite (read_frame_count _ _ _ R u Tier) in Index.
      rewrite Top,!(read_framed_field _ (heap s) (heap t) u i _ R). exact (Names _ _ Tier Index).
Qed.
Lemma anon k s vs t :
  Ready (heap s) -> invoke P (exec P k) "intern_nanon" [] s = Ok (vs,t) ->
  RomResult (heap t) (hd (W 0) vs).
Proof.
  intros Start Call.
  destruct (AguaLPendingParamNamesIntern.anonymous _ _ _ _ (proj2 (proj2 Start)) Call)
    as [Stores Read].
  exact (conj (keep_resources Anonymous k [] s vs t Call Start Stores ltac:(discriminate)) Read).
Qed.
Lemma num k p n s vs t :
  RomResult (heap s) p -> invoke P (exec P k) "intern_nnum" [p;n] s = Ok (vs,t) ->
  RomResult (heap t) (hd (W 0) vs).
Proof.
  intros [Start Prev] Call.
  destruct (AguaLPendingParamNamesIntern.number _ _ _ _ _ _ (proj2 (proj2 Start)) Prev Call)
    as [Stores Read].
  exact (conj (keep_resources Numeric k [p;n] s vs t Call Start Stores ltac:(discriminate)) Read).
Qed.
Lemma str k p o n s vs t :
  RomResult (heap s) p -> U o + U n <= U (poolTop (heap s)) ->
  invoke P (exec P k) "intern_nstr" [p;o;n] s = Ok (vs,t) ->
  RomResult (heap t) (hd (W 0) vs).
Proof.
  intros [Start Prev] Bounds Call.
  destruct (AguaLPendingParamNamesIntern.text _ _ _ _ _ _ _ (proj2 (proj2 Start)) Prev Call)
    as [Stores Read].
  split;[|exact Read]. apply (keep_resources Text k [p;o;n] s vs t Call Start Stores).
  intros _. destruct Start as [OK [Before [g State]]]. destruct Prev as (nf & parent & Tree).
  pose proof (name_memory_syntax_sound _ _ _ _ _ State Tree) as Denotes.
  destruct (string_invoke_pool g _ P k "intern_nstr" "lit_hash" "nstr_find" "nstr_match"
    "limbs_eq" "nstr_push" (W 67108864) (W 2214592512) s p o n vs t
    State Before Bounds Denotes AguaLPendingParamNamesIntern.string_bases
    checker_lit_hash_lookup checker_limbs_eq_lookup checker_nstr_match_lookup
    checker_nstr_find_lookup checker_nstr_push_lookup checker_intern_nstr_lookup Call)
    as (_ & _ & _ & After). exact After.
Qed.
Lemma put k start n s vs t p :
  RomResult (heap s) p ->
  invoke P (exec P k) "rom_put" [start;n] s = Ok (vs,t) ->
  RomResult (heap t) p /\ U (hd (W 0) vs) + U n <= U (poolTop (heap t)).
Proof.
  intros [[Pool [Bounds [g Store]]] Prev] Run.
  pose proof (AguaLPendingParamNamesFrame.readable k "rom_put" [start;n] s vs t p eq_refl Run Prev) as Parent.
  destruct (rom_put_invoke _ _ _ _ _ _ _ _ _ AguaLPendingPinPool.put_code Run)
    as (Values & Locals & Final & Room).
  assert (Top : poolTop (heap t) = add (poolTop (heap s)) n).
  { rewrite Final. exact (rom_pool_top _ _ _ _ Pool). }
  assert (End : U (poolTop (heap t)) = U (poolTop (heap s)) + U n).
  { rewrite Top. exact (pool_slice_add_unsigned _ _ (pool_room_small _ _ _ (pool_ok_small _ Pool) Room)). }
  split;[split;[|exact Parent]|subst vs;rewrite End;apply Z.le_refl].
  pose proof (rom_pool_write_frame (heap s) (bytes (heap s) 244) start n) as Write.
  rewrite <- Final in Write. split.
  - exact (pool_ok_append _ _ _ Pool Write Top Room).
  - split.
    + apply (string_write_pool_bounded _ _ Write);[rewrite End;pose proof (U_range n);lia|exact Bounds].
    + exists g. refine (string_name_stores g _ _ Write _ Bounds Store).
      rewrite Final. exact (rom_pool_prefix _ _ _ _ Pool Room).
Qed.
End AguaLPendingParamNamesRomPool.
