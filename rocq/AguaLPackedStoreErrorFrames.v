(** Packed-store bounds guards retain frames on cached, constant and computed tiers. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare X64RegFrame X64FullFrame X64ExitHoare
  AguaL AguaLCompilerLeaf AguaLOperands AguaLLeafObservation AguaLTemps AguaLCompileExpr AguaLCompilerRead
  AguaLArrayMemory AguaLHeapView AguaLTier AguaLGenObserve AguaLGenContract
  AguaLCompileContext AguaLCompileStmt AguaLStoreSuffix AguaLByteCommand AguaLTierStorePrefix.
Import ListNotations X64Words X64 X64Hoare X64RegFrame X64FullFrame X64ExitHoare
  AguaLCompilerLeaf AguaLOperands AguaLLeafObservation AguaLTemps AguaLCompileExpr AguaLCompilerRead
  AguaLArrayMemory AguaLHeapView AguaLTier AguaLGenObserve AguaLGenContract
  AguaLCompileContext AguaLCompileStmt AguaLStoreSuffix AguaLByteCommand AguaLTierStorePrefix.
Open Scope Z_scope.
Set Implicit Arguments.
From ConLeche Require Import X64Frames X64FrameExit AguaLPackedStoreSuffix AguaLStoreErrorFrames.
Import X64Frames X64FrameExit AguaLPackedStoreSuffix AguaLStoreErrorFrames.
Module AguaLPackedStoreErrorFrames.
Theorem packed_store_observed_error_frame A c w l a d ln bs : WordFacts (exprContext c) w l d a ->
  addr d ln=descriptor d (halvesLength (exprContext c) a) ->
  2*Z.of_nat (List.length (AguaL.words (AguaL.heap l) a))<=U (regs d RAX) ->
  FrameExits (st32Code ln bs) "ca_error"%string A d.
Proof.
  intros Words Len Bound; eapply checkedStore_error_frame with (k:=PackedStore) (n:=2*Z.of_nat (List.length (AguaL.words (AguaL.heap l) a)));
    [rewrite Len; exact (halfLengthReads Words)|pose proof (wordLengthFits Words); unfold wordModulus in *; lia|exact Bound].
Qed.
Theorem packed_computed_error_frame A c w l a tier d u :
  WordFacts (exprContext c) w l d (AguaL.tierA a u) -> TierLayout (exprContext c) a ->
  isSimple tier=true -> Ready (leafContext (exprContext c)) tier d u ->
  2*Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tierA a u)))<=U (regs d RAX) ->
  FrameExits (loadTier c tier++tierDesc RCX++packedStoreBody c a RCX) "ca_error"%string A d.
Proof.
  intros Words Layout Simple Ready Bound; rewrite app_assoc; eapply frame_exits_prefix;
    [exact (@loadTier_mask_correct c tier d u Simple Ready)|].
  intros mid V; split; [eapply rf_scratch with (A:=oneReg RCX); [intros r Eq; unfold oneReg in Eq; subst r; unfold scratch; auto|exact (rv_frame V)]|].
  unfold packedStoreBody; eapply packed_store_observed_error_frame with (a:=AguaL.tierA a u).
  - eapply wordFacts_regFrame; [exact (rv_frame V)|unfold oneReg; discriminate|exact Words].
  - apply (@tdesc_half_length (exprContext c) a mid RCX u Layout (rv_value V)).
  - rewrite (rf_regs (rv_frame V) RAX ltac:(unfold oneReg; discriminate)); exact Bound.
Qed.
Theorem packed_tail_error_frame A c w l a tier d u :
  WordFacts (exprContext c) w l d (AguaL.tierA a u) -> PackedLayout (exprContext c) a tier ->
  isSimple tier=true -> Ready (leafContext (exprContext c)) tier d u ->
  CachedTier (exprContext c) l d -> AguaL.evalE tier l=AguaL.Ok u ->
  2*Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tierA a u)))<=U (regs d RAX) ->
  FrameExits (packedStoreTail c a tier) "ca_error"%string A d.
Proof.
  intros Words Layout Simple Ready Cache ET Bound; unfold packedStoreTail,PackedLayout in *;
    destruct (isT (exprContext c) tier) eqn:Cached.
  - assert (Mask : regs d RSI=tierBit u) by (eapply cachedTier_use; eauto).
    unfold packedStoreBody; eapply packed_store_observed_error_frame with (a:=AguaL.tierA a u); [exact Words|
      apply (@tdesc_half_length (exprContext c) a d RSI u Layout Mask)|exact Bound].
  - destruct tier.
    { cbn [AguaL.evalE] in ET; inversion ET; subst u; eapply packed_store_observed_error_frame; [exact Words|reflexivity|exact Bound]. }
    all: eapply packed_computed_error_frame; [exact Words|exact Layout|exact Simple|exact Ready|exact Bound].
Qed.
Print Assumptions packed_tail_error_frame.
End AguaLPackedStoreErrorFrames.
