(** The three pool paths append to the current tier. Every successful
    copy must preserve the prefix below its initial address. No source
    validity, name grammar, or semantic condition on copied values is needed. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaPoolPrefix AguaLPendingGraphState AguaLPendingPinResources
  AguaLArenaGrowthFrame AguaLArenaWriteRecord AguaLArenaWriteRecordValue
  AguaLFrontPoolRoom AguaLFrontStrPutPool AguaLFrontPoolPrefixFrame
  AguaLFrontStringWriteFrame AguaLRomPoolMemory AguaLRomPutCode AguaLRomPutExecution
  AguaCheckerSourceProgram AguaCheckerSourceData.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaPoolPrefix AguaLPendingGraphState AguaLPendingPinResources
  AguaLArenaGrowthFrame AguaLArenaWriteRecord AguaLArenaWriteRecordValue
  AguaLFrontPoolRoom AguaLFrontStrPutPool AguaLFrontPoolPrefixFrame
  AguaLFrontStringWriteFrame AguaLRomPoolMemory AguaLRomPutCode AguaLRomPutExecution.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingPinPool.
Local Notation P := AguaCheckerSourceProgram.

Lemma put_code : lookup P "rom_put" = Some (exactRomPut AguaCheckerSourceData0007).
Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram run invoke exec U W add sub set64 poolTier poolIndex.

Definition Tail top m t :=
  GrowthFrame (tierA 0 (poolTier top)) m t /\
  forall i, U i < U (poolIndex top) ->
    readWord t (tierA 0 (poolTier top)) i = readWord m (tierA 0 (poolTier top)) i.

Lemma written top m pos value :
  U (poolIndex top) <= U pos ->
  Tail top m (set64 m (tierA 0 (poolTier top)) pos value).
Proof.
  intro Fresh. split; [apply growth_frame_store|].
  intros i Old. apply read_word_set64_index. intro Same. subst i. lia.
Qed.

Lemma chain top m t u : Tail top m t -> Tail top t u -> Tail top m u.
Proof.
  intros [A B] [C D]. split; [exact (growth_frame_trans _ _ _ _ A C)|].
  intros i Old. rewrite D,B by exact Old. reflexivity.
Qed.

Lemma finish x m t n :
  Current x m -> PoolRoom m (poolTop m) n -> Tail (poolTop m) m t ->
  Current x (set64 t (tier0 1) (W 0) (add (poolTop m) n)).
Proof.
  intros Live Room [Frame Old]. pose proof (proj1 (proj1 Live)) as OK.
  apply (AguaLPendingPinResources.append _ _ _ n Live); [| | |exact Room].
  - constructor.
    + intro a. exact (growth_bytes _ _ _ Frame a).
    + intro g. exact (growth_globals _ _ _ Frame g).
    + intro a. rewrite size_set64. exact (growth_sizes _ _ _ Frame a).
    + intros a Pool Ctl. rewrite words_set64_other by exact Ctl.
      apply (growth_words _ _ _ Frame). intro Same. apply (f_equal arr) in Same.
      exact (Pool Same).
    + intros i Outside. rewrite read_word_set64_index by congruence.
      unfold readWord. rewrite (growth_words _ _ _ Frame);
        [reflexivity|intro Same; apply (f_equal arr) in Same; discriminate].
  - intros address Before. rewrite pool_read_control.
    exact (pool_prefix_from_tier _ _ _ (pool_ok_top _ OK) Frame Old address Before).
  - unfold poolTop at 1. apply read_word_here. unfold bound.
    rewrite (U_W 0),(growth_sizes _ _ _ Frame). change (0 mod wordModulus) with 0.
    apply Z.ltb_lt. exact (proj1 OK).
Qed.

Theorem put x k s start count vs t :
  Current x (heap s) ->
  invoke P (exec P k) "rom_put" [start;count] s = Ok (vs,t) ->
  Current x (heap t).
Proof.
  intros Live Run.
  destruct (rom_put_invoke _ _ _ _ _ _ _ _ _ put_code Run) as (_ & _ & Last & Room).
  rewrite Last. pose proof (proj1 (proj1 Live)) as OK.
  exact (AguaLPendingPinResources.append _ _ _ count Live
    (rom_pool_write_frame _ _ _ _) (rom_pool_prefix _ _ _ _ OK Room)
    (rom_pool_top _ _ _ _ OK) Room).
Qed.

Theorem literal x m value :
  Current x m ->
  bound (poolIndex (poolTop m)) (words m (tierA 0 (poolTier (poolTop m)))) = true ->
  Current x (set64 (poolStore m (poolTop m) value) (tier0 1) (W 0) (add (poolTop m) (W 1))).
Proof.
  intros Live Room. unfold bound in Room. apply Z.ltb_lt in Room.
  apply (finish _ _ _ _ Live).
  - unfold PoolRoom. rewrite (U_W 1). change (1 mod wordModulus) with 1. lia.
  - apply written. apply Z.le_refl.
Qed.

End AguaLPendingPinPool.
Print Assumptions AguaLPendingPinPool.finish
  AguaLPendingPinPool.put
  AguaLPendingPinPool.literal.
