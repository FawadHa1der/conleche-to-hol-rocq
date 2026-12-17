(** Follow tag one in promote_slice. The allocation and both branch
    outcomes lead to the actual promote_l_list entry. No EREC size
    assumption is needed for width alone. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame AguaCheckerSourceProgram
  AguaLArenaPromotionList AguaLArenaPromotionSlice AguaLEnvPromoteSlice
  AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingRuleStartFill AguaLPendingRuleStartIw AguaLPendingRuleStartPromote
  AguaCheckerSourcePart042.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
  AguaLArenaPromotionList AguaLArenaPromotionSlice AguaLPendingLqPath
  AguaLPendingSliceTrace AguaLPendingSliceHandoff AguaLPendingRuleStartFill.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingRuleStartSlice.
Local Notation P := AguaCheckerSourceProgram.

Lemma kind : sliceKind (W 1) = AguaLArenaPromotionList.Levels.
Proof. reflexivity. Qed.
Lemma different : X64Words.eqb (W 1) (W 0) = false.
Proof. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram W U X64Words.eqb exec invoke run promoteList.
Section Loaded.
Variables input pins : list X64Words.byte.
Variable fuel : nat.
Local Notation At := (site fuel (loaded input pins)).
Definition Started k depth src n m :=
  At "promote_slice" k (body AguaCheckerSourceFn1356)
    (State m (localsInit [W 1;depth;src;n])).
Definition resume m depth src n bases :=
  setLocs (State m (localsInit [W 1;depth;src;n])) [4%nat] bases.
Lemma start k depth src n m bases mid :
  Started (Datatypes.S k) depth src n m ->
  run P k "erec_alloc" [n] m = Ok (bases,mid) ->
  AguaLPendingRuleStartPromote.Started input pins fuel k depth src n (hd (W 0) bases) mid.
Proof.
  intros Path Alloc.
  change (At "promote_slice" (Datatypes.S k) sliceBody
    (State m (localsInit [W 1;depth;src;n]))) in Path. unfold sliceBody in Path.
  assert (FirstCall : step P (exec P k) (Call [4%nat] "erec_alloc" [Var 3])
    (State m (localsInit [W 1;depth;src;n])) = Ok (Normal,resume mid depth src n bases)).
  { cbn [step evalArgs evalE bind locals localsInit nth]. rewrite invoke_from_run.
    cbn [heap]. rewrite Alloc. reflexivity. }
  pose proof (@Second _ _ _ _ _ _ _ _ _ _ Path FirstCall) as ToNames.
  assert (SkipNames : step P (exec P k)
    (Ite (Compare AguaL.Eq (Var 0) (Const (W 0))) (sliceBranch Names) Skip)
    (resume mid depth src n bases) = Ok (Normal,resume mid depth src n bases)).
  { cbn [step evalC evalCmp evalE bind resume locals localsInit setLocs setLoc nth Nat.eqb].
    rewrite different. reflexivity. }
  pose proof (@Second _ _ _ _ _ _ _ _ _ _ ToNames SkipNames) as ToLevels.
  assert (LevelTag : evalC (Compare AguaL.Eq (Var 0) (Const (W 1)))
    (resume mid depth src n bases) = Ok true).
  { change (Ok (X64Words.eqb (W 1) (W 1)) = Ok true). now rewrite X64Words.eqb_refl. }
  pose proof (@Branch _ _ _ _ _ _ _ _ _ _ _ (@First _ _ _ _ _ _ _ _ _ ToLevels) LevelTag) as Inside.
  change (At "promote_slice" (Datatypes.S k) (sliceBranch AguaLArenaPromotionList.Levels)
    (resume mid depth src n bases)) in Inside. unfold sliceBranch in Inside.
  exact (@Descend _ _ _ _ _ _ _ _ _ _ [depth;src;n;hd (W 0) bases] _
    (@First _ _ _ _ _ _ _ _ _ Inside) eq_refl (AguaLEnvPromoteSlice.list_code AguaLArenaPromotionList.Levels)).
Qed.
Theorem selected k depth src n s vs t :
  Started k depth src n (heap s) ->
  invoke P (exec P k) "promote_slice" [W 1;depth;src;n] s = Ok (vs,t) ->
  AguaLPendingRuleStartPromote.Source (heap s) src n ->
  vs = [hd (W 0) vs] /\ Preserve (heap s) (heap t) /\ Filled (heap t) (hd (W 0) vs) n.
Proof.
  intros Path Run Input. destruct k as [|k].
  { destruct (@invoke_body _ _ _ _ _ _ _ _ AguaLEnvPromoteSlice.slice_code Run)
      as (r & last & Body & _). rewrite exec_zero in Body. discriminate. }
  rewrite (promote_slice_execution P k s (W 1) depth src n AguaLEnvPromoteSlice.slice_code
    (AguaLEnvPromoteSlice.list_code _)) in Run. rewrite kind in Run.
  destruct (run P k "erec_alloc" [n] (heap s))
    as [[bases mid]|err] eqn:Alloc; [|discriminate].
  cbv zeta in Run.
  destruct (promoteList P AguaLArenaPromotionList.Levels k mid depth src n (hd (W 0) bases))
    as [last|err] eqn:Copied; [|discriminate].
  injection Run as Values Final. subst vs t.
  destruct (AguaLPendingRuleStartIw.allocation _ _ _ _ _ Alloc) as [Frame _].
  destruct (AguaLEnvPromoteSlice.realized _ _ _ _ _ _ _ _ Copied) as [ws Trace].
  destruct (AguaLPendingRuleStartPromote.writes input pins fuel _ _ _ _ _ _ _ _ Trace
    (start _ _ _ _ _ _ _ Path Alloc) (AguaLPendingRuleStartPromote.move _ _ _ _ Frame Input))
    as [Kept FilledHere].
  exact (conj eq_refl (conj (chain _ _ _ (frame _ _ Frame) Kept) FilledHere)).
Qed.
End Loaded.
End AguaLPendingRuleStartSlice.
