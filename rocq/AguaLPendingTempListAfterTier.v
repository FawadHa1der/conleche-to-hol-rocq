(** Along scratch paths with no entry into a reset or low allocator,
    every completed prefix keeps the cursor tier. The actual loaded
    capacity proof supplies the arithmetic bound at each commit. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLAbiLayout
  AguaLBceLoads AguaLBceState AguaLInlineBody AguaLArenaMemory
  AguaLArenaPool AguaLArenaPoolAddress AguaLArenaWriteRecordValue
  AguaLProtectedControlCell AguaLProtectedArray AguaLPendingLqPath
  AguaLPendingSliceTrace AguaLPendingSliceHandoff AguaLPendingSliceBypass
  AguaLPendingSliceOwners AguaLPendingSliceCursor AguaLPendingSliceFrontier
  AguaLBce AguaLBceFacts AguaLBcePostContract AguaLBcePost AguaLFrontPoolRoom
  AguaLPendingSliceWrites AguaLPendingSliceBounds AguaCheckerSourceProgram
  AguaLPendingSliceCapacity AguaLPendingSliceBinary AguaLPendingSliceClosed
  AguaLPendingSliceScratch AguaLPendingSlicePoolTier.
Import ListNotations X64Words X64CompilerBin AguaL AguaLAbiLayout
  AguaLBceLoads AguaLBceState AguaLArenaMemory
  AguaLArenaPool AguaLArenaPoolAddress AguaLArenaWriteRecordValue
  AguaLProtectedControlCell AguaLProtectedArray AguaLPendingLqPath
  AguaLPendingSliceTrace AguaLPendingSliceHandoff AguaLPendingSliceBypass
  AguaLPendingSliceOwners AguaLPendingSliceCursor AguaLPendingSliceFrontier
  AguaLBceFacts AguaLBcePostContract AguaLBcePost AguaLFrontPoolRoom
  AguaLPendingSliceWrites AguaLPendingSliceBounds AguaLPendingSliceCapacity.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListAfterTier.
Local Notation P := AguaCheckerSourceProgram.
Local Notation tag := AguaLPendingSlicePoolTier.tag.
Definition direct f := AguaLPendingSliceScratch.unchanged f &&
  negb (isolated f || String.eqb f "pool_copy0").
Definition flag_safe := controlSafeb (W 1) direct.
Lemma closed : ControlClosed (W 1) direct P.
Proof. apply control_program_closed. vm_compute. reflexivity. Qed.
Lemma main f : direct f = true -> isolated f = false.
Proof.
  unfold direct. intro Good. apply andb_true_iff in Good as [_ Other].
  destruct (isolated f); [discriminate Other|reflexivity].
Qed.
Local Opaque AguaCheckerSourceProgram abiFuelM W U X64Words.eqb add set64 direct.
Section Actual.
Variables input pins : list X64Words.byte.
Local Notation At := (site abiFuelM (loaded input pins)).
Lemma limits : Strong input pins.
Proof. exact (AguaLPendingSliceBinary.strong input pins (AguaLPendingSliceClosed.writers _ _)). Qed.
Lemma capacity owner k c s : At owner k c s -> direct owner = true -> Capacity (heap s).
Proof.
  intros Path Where.
  exact (AguaLPendingSliceCapacity.reached input pins limits _ _ _ _ Path (main _ Where)).
Qed.
Lemma plain k c s r t : ordinary c = true ->
  exec P (Datatypes.S k) c s = Ok (r,t) -> tag t = tag s.
Proof.
  unfold ordinary. intros Safe Run. apply andb_true_iff in Safe as [Top _].
  rewrite exec_unroll in Run. exact (AguaLPendingSlicePoolTier.plain _ _ _ _ _ Top Run).
Qed.
Lemma commit owner k a i e s r t :
  safe owner (St64 a i e) = true ->
  At owner (Datatypes.S k) (St64 a i e) s ->
  exec P (Datatypes.S k) (St64 a i e) s = Ok (r,t) ->
  direct owner = true -> tag t = tag s.
Proof.
  intros Safe Path Run Where.
  cbn [safe] in Safe. apply orb_true_iff in Safe as [Simple|Change].
  { exact (plain _ _ _ _ _ Simple Run). }
  apply andb_true_iff in Change as [Allowed Update].
  destruct i as [w|x|op l d|z j|z j|z|z|cmp l d|data j|g|z tier j|z tier|source j|z tier j|z tier j high]; try discriminate Update.
  destruct e as [q|x|op b d|z j|z j|z|z|cmp l d|data j|g|z tier j|z tier|source j|z tier j|z tier j high]; try discriminate Update.
  destruct op; try discriminate Update. cbn [publish] in Update.
  apply andb_true_iff in Update as [Array Index]. apply Nat.eqb_eq in Array.
  apply X64Words.eqb_spec in Index. subst w a.
  rewrite exec_unroll in Run. cbn [step evalE bind] in Run.
  destruct (evalE b s) as [x|err] eqn:Base; cbn [bind] in Run; [|discriminate].
  destruct (evalE d s) as [y|err] eqn:Size; cbn [bind] in Run; [|discriminate].
  destruct (bound (W 0) (words (heap s) (tier0 1))) eqn:Inside;[|discriminate].
  injection Run as N Last. subst t.
  pose proof (capacity _ _ _ _ Path Where) as Old.
  destruct (limits owner k b d s x y Allowed Path Base Size Old) as [Same Room].
  change (poolTier (poolTop (set64 (heap s) (tier0 1) (W 0) (add x y))) =
    poolTier (poolTop (heap s))).
  unfold poolTop at 1. rewrite read_word_here by exact Inside.
  rewrite (pool_slice_tier _ _ (pool_room_small _ _ _ (proj1 Old) Room)). exact Same.
Qed.
Definition Prefix n :=
  forall c owner s r t, At owner n c s -> direct owner = true ->
    flag_safe c = true -> exec P n c s = Ok (r,t) -> tag t = tag s.
Lemma call k owner outputs f args s values replies t :
  Prefix k -> direct f = true ->
  At owner (Datatypes.S k) (Call outputs f args) s ->
  evalArgs args s = Ok values ->
  invoke P (exec P k) f values s = Ok (replies,t) ->
  tag t = tag s.
Proof.
  intros IH Select Path Args Run.
  unfold invoke in Run. destruct (lookup P f) as [fd|] eqn:Lookup;[|discriminate].
  destruct (bind_ok Run) as [[r u] [Body Final]]. injection Final as Values End. subst t.
  exact (IH (body fd) f _ _ _ (@Descend _ _ _ _ _ _ _ _ _ _ _ _ Path Args Lookup)
    Select (closed _ _ Select Lookup) Body).
Qed.
Lemma next k : Prefix k -> Prefix (Datatypes.S k).
Proof.
  intros IH c. induction c as
    [|x e|a j e|a j e|c IHc d IHd|b c IHc d IHd|b c IHc|
     |es|xs f args|e|g e|a tier j e|dest di source si n|dest di source si n|
     x source j e classes|a tier j e];
    intros owner s r t Path Where Clear Run;
    pose proof (AguaLPendingSliceCapacity.outside input pins _ _ _ _ Path (main _ Where)) as Safe;
    cbn [safe] in Safe;
    try match type of Run with
    | exec _ _ ?code _ = _ => exact (plain k code s r t Safe Run)
    end.
  - exact (commit owner k a j e s r t Safe Path Run Where).
  - unfold flag_safe in Clear. cbn [controlSafeb] in Clear. apply andb_true_iff in Clear as [A B].
    rewrite exec_unroll in Run. cbn [step] in Run.
    destruct (bind_ok Run) as [[flag mid] [One Rest]].
    assert (After : tag mid = tag s).
    { apply (IHc owner s flag mid (@First _ _ _ _ _ _ _ _ _ Path) Where A).
      rewrite exec_unroll. exact One. }
    destruct flag.
    + refine (eq_trans _ After).
      apply (IHd owner mid r t (@Second _ _ _ _ _ _ _ _ _ _ Path One) Where B).
      rewrite exec_unroll. exact Rest.
    + injection Rest as Signal Last. subst t. exact After.
    + injection Rest as Signal Last. subst t. exact After.
  - unfold flag_safe in Clear. cbn [controlSafeb] in Clear. apply andb_true_iff in Clear as [A B].
    rewrite exec_unroll in Run. cbn [step] in Run.
    destruct (bind_ok Run) as [value [Condition Result]].
    pose proof (@Branch _ _ _ _ _ _ _ _ _ _ _ Path Condition) as Chosen.
    destruct value.
    + apply (IHc owner s r t Chosen Where A). rewrite exec_unroll. exact Result.
    + apply (IHd owner s r t Chosen Where B). rewrite exec_unroll. exact Result.
  - rewrite exec_unroll in Run. cbn [step] in Run.
    destruct (bind_ok Run) as [value [Condition Result]]. destruct value.
    + destruct (bind_ok Result) as [[flag mid] [Body Rest]].
      assert (After : tag mid = tag s).
      { apply (IHc owner s flag mid (@LoopBody _ _ _ _ _ _ _ _ _ Path Condition) Where Clear).
        rewrite exec_unroll. exact Body. }
      destruct flag.
      * exact (eq_trans (IH (While b c) owner mid r t
          (@Iterate _ _ _ _ _ _ _ _ _ _ Path Condition Body) Where Clear Rest) After).
      * injection Rest as Signal Last. subst t. exact After.
      * injection Rest as Signal Last. subst t. exact After.
    + injection Result as Signal Last. subst t. reflexivity.
  - rewrite exec_unroll in Run. cbn [step] in Run.
    destruct (bind_ok Run) as [values [Args Rest]].
    destruct (bind_ok Rest) as [[replies mid] [Call Result]].
    injection Result as Signal Last. subst t. unfold AguaLPendingSlicePoolTier.tag.
    rewrite setLocs_heap. exact (call _ _ _ _ _ _ _ _ _ IH Clear Path Args Call).
Qed.
Theorem sound k : Prefix k.
Proof.
  induction k as [|k IH]; [intros c name s r t _ _ _ Run;discriminate|exact (next k IH)].
Qed.
End Actual.
End AguaLPendingTempListAfterTier.
Print Assumptions AguaLPendingTempListAfterTier.closed
  AguaLPendingTempListAfterTier.capacity
  AguaLPendingTempListAfterTier.sound.
