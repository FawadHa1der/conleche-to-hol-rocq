(** The three persistent wrappers disable scratch before
    invoking the corresponding constructor. A successful nested
    call then yields a persistent chain. For strings the optional
    copy needs live slices, without any UTF-8 premise. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame AguaCheckerSourceProgram
  X64CompilerBin AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace
  AguaLPendingSliceHandoff AguaLPendingPinReadLevel AguaLPendingExprRows
  AguaLPendingMissScope AguaLPendingKeyValues AguaLPendingParamStartChain
  AguaLPendingParamNamesFrame AguaLPendingParamNamesIntern
  AguaLPendingPromoteBracket AguaLPendingPromoteNames AguaLCheckerPersistentString
  AguaLArenaPool AguaLArenaPoolPrefix AguaLArenaPoolCopy0Facts
  AguaLArenaNameStringSlices AguaLArenaNameLiveSliceFrame
  AguaLArenaNameAnonPromotionBracket AguaLArenaNameNumberPromotionBracket
  AguaLArenaNameStringPromotionBracket AguaLArenaNameStringPromotionPreparation
  AguaLArenaStoreReflag.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
  X64CompilerBin AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace
  AguaLPendingSliceHandoff AguaLPendingParamStartChain
  AguaLPendingParamNamesIntern AguaLCheckerPersistentString
  AguaLArenaPool AguaLArenaPoolPrefix AguaLArenaPoolCopy0Facts
  AguaLArenaNameStringSlices AguaLArenaNameLiveSliceFrame
  AguaLArenaNameAnonPromotionBracket AguaLArenaNameNumberPromotionBracket
  AguaLArenaNameStringPromotionBracket AguaLArenaNameStringPromotionPreparation
  AguaLArenaStoreReflag.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingParamNamesWrapper.
Local Notation P := AguaCheckerSourceProgram.
Local Notation Named := AguaLPendingKeyValues.Named.

Definition TextReady m o n := Stores m /\
  (1099511627776 <= U o -> PoolOK m /\ NameStringSlices m /\ PoolSliceLive m o n).
Local Opaque AguaCheckerSourceProgram W U set64 ld64 exec invoke poolTop.
Lemma copy k s ready p :
  TextReady (heap s) (locals s 1) (locals s 2) -> Chain (heap s) p ->
  PiNStrCopyReady P (exec P k) s ready -> Stores (heap ready) /\ Chain (heap ready) p.
Proof.
  intros [[g State] OnCopy] Prev Path. destruct Path as [Low|vs t High Run].
  - exact (conj (ex_intro _ g State) Prev).
  - pose proof (pi_nstr_low_false _ High) as Offset.
    destruct (OnCopy Offset) as (Pool & Slices & Live).
    assert (Scratch : 1099511627776 <= U (poolTop (heap s))).
    { pose proof (proj1 Live). pose proof (U_range (locals s 2)). lia. }
    destruct (pool_copy0_literal_scratch P k s _ _ vs t checker_pool_copy0 checker_pool_alloc0
      Pool Scratch Live Offset Run) as (_ & _ & Success).
    destruct (grow0_name_stores _ _ _ Pool (scratch_copy_growth _ _ _ _ Success) Slices State)
      as [Valid _].
    split;[exists g;exact Valid|].
    exact (AguaLPendingParamNamesFrame.keep k "pool_copy0" _ _ _ _ p eq_refl Run Prev).
Qed.
Lemma anon k s vs t :
  Stores (heap s) -> invoke P (exec P k) "pi_nanon" [] s = Ok (vs,t) ->
  Chain (heap t) (hd (W 0) vs).
Proof.
  intros Valid Run.
  destruct (pi_nanon_literal_success _ _ _ _ _ AguaLPendingPromoteBracket.anon_code Run)
    as (_ & j & saved & answers & after & _ & [_ Bound Call _] & Values & Final).
  pose proof (proj2 (AguaLPendingParamNamesIntern.anonymous j
    (piNAnonCleared (State (heap s) (localsInit [])) saved) answers after (cleared _ Valid) Call)) as Read.
  rewrite Values,Final. apply AguaLPendingParamNamesFrame.reflag.
  exact (persistent_call AguaLPendingPromoteNames.Anonymous j [] _ _ _ Call
    (reflag_flag_read _ (W 0) Bound) Read).
Qed.
Lemma num k s p n vs t :
  Stores (heap s) -> Chain (heap s) p ->
  invoke P (exec P k) "pi_nnum" [p;n] s = Ok (vs,t) ->
  Chain (heap t) (hd (W 0) vs).
Proof.
  intros Valid Prev Run.
  destruct (pi_nnum_literal_success _ _ _ _ _ _ _ AguaLPendingPromoteBracket.number_code Run)
    as (_ & j & saved & answers & after & _ & [_ Bound Call _] & Values & Final).
  pose proof (named _ _ (AguaLPendingParamNamesFrame.reflag _ (W 0) _ Prev)) as Parent.
  pose proof (proj2 (number j (piNNumCleared (State (heap s) (localsInit [p;n])) saved)
    p n answers after (cleared _ Valid) Parent Call)) as Read.
  rewrite Values,Final. apply AguaLPendingParamNamesFrame.reflag.
  exact (persistent_call AguaLPendingPromoteNames.Numeric j [p;n] _ _ _ Call
    (reflag_flag_read _ (W 0) Bound) Read).
Qed.
Lemma str k s p o n vs t :
  TextReady (heap s) o n -> Chain (heap s) p ->
  invoke P (exec P k) "pi_nstr" [p;o;n] s = Ok (vs,t) ->
  Chain (heap t) (hd (W 0) vs).
Proof.
  intros Before Prev Run.
  destruct (pi_nstr_literal_success _ _ _ _ _ _ _ _ checker_pi_nstr Run)
    as (_ & j & ready & saved & answers & after & _ & Path & [_ Bound Call _] &
      Parent & Length & Values & Final).
  destruct (copy j (State (heap s) (localsInit [p;o;n])) ready p Before Prev Path) as [Valid Here].
  rewrite Parent,Length in Call.
  pose proof (named _ _ (AguaLPendingParamNamesFrame.reflag _ (W 0) _ Here)) as Ancestor.
  pose proof (proj2 (text j (piNStrCleared ready saved) p (locals ready 1) n answers after
    (cleared _ Valid) Ancestor Call)) as Read.
  rewrite Values,Final. apply AguaLPendingParamNamesFrame.reflag.
  exact (persistent_call AguaLPendingPromoteNames.Text j [p;locals ready 1;n] _ _ _ Call
    (reflag_flag_read _ (W 0) Bound) Read).
Qed.
End AguaLPendingParamNamesWrapper.
