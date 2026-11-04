(** Full Scan8 result refinement retains real register/memory frames at error exits. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Hoare X64RegisterExit AguaL AguaLArrayMemory AguaLTier AguaLCompileExpr
  AguaLHeapView AguaLRomRead AguaLCompileContext AguaLCompileStmt AguaLAllocationFacts AguaLLocalTarget AguaLLocalState
  AguaLAssignmentCommand AguaLBulkByteSetup AguaLScanCode AguaLScanCommand.
Import ListNotations X64Words X64 X64Hoare X64RegisterExit AguaLArrayMemory AguaLTier AguaLCompileExpr AguaLHeapView AguaLRomRead
  AguaLCompileContext AguaLCompileStmt AguaLAllocationFacts AguaLLocalTarget AguaLLocalState AguaLAssignmentCommand
  AguaLBulkByteSetup AguaLScanCode AguaLScanCommand.
Open Scope Z_scope.
Set Implicit Arguments.
From ConLeche Require Import AguaLScanAdvance AguaLScanSetupErrorFrames AguaLScanRefinement.
Import AguaLScanAdvance AguaLScanSetupErrorFrames AguaLScanRefinement.
Module AguaLScanResultFrames.
Theorem compile_scan_error_frame c path w l x s i e classes d index endValue : AllocationGood c ->
  ByteSetupInputs c w l d s i e index endValue -> (sourceLength l s<U endValue \/ U endValue<U index) ->
  RegExits (compileS c path (AguaL.Scan8 x s i e classes)) "ca_error"%string scanRegs d.
Proof.
  intros Good Input Bad; cbn [compileS]; apply reg_exits_suffix; rewrite scan8_factor; apply reg_exits_suffix; exact (@scanSetup_error_frame c w l s i e d index endValue Good Input Bad).
Qed.
Theorem compile_scan_result_frame c path p run w l x s i e classes d index endValue : AllocationGood c ->
  AguaL.evalE i l=AguaL.Ok index -> AguaL.evalE e l=AguaL.Ok endValue -> ByteSetupInputs c w l d s i e index endValue ->
  List.length classes=256%nat -> BytesAt (dmem d) classes (descriptor d (romOffset (exprContext c) classes)) ->
  localOwned c x d -> LocalsAt c l d -> CachedTier (exprContext c) l d -> (x<localsCount c)%nat ->
  8*Z.of_nat (localsCount c)<=wordModulus ->
  match AguaL.step p run (AguaL.Scan8 x s i e classes) l with
  | AguaL.Ok (signal,l')=>signal=AguaL.Normal /\
      Triple (compileS c path (AguaL.Scan8 x s i e classes)) (fun t=>t=d)
        (fun t=>AssignmentResult c x (AguaL.Const (W 0)) d (scanValue l s classes index endValue) t /\
          LocalsAt c l' t /\ CachedTier (exprContext c) l' t)
  | AguaL.Error err=>err=AguaL.OutOfBounds /\ RegExits (compileS c path (AguaL.Scan8 x s i e classes)) "ca_error"%string scanRegs d
  end.
Proof.
  intros Good I E Input Size Classes Owned Locals Cache X Fit; rewrite (@scan_step_evaluated p run l x s i e classes index endValue I E).
  destruct ((U index<=?U endValue) && (U endValue<=?sourceLength l s)) eqn:Bound; split; [reflexivity| |reflexivity|].
  - apply andb_true_iff in Bound; destruct Bound as [Order End]; apply Z.leb_le in Order,End.
    exact (@compile_scan_state c path w l x s i e classes d index endValue Good Input Order End Size Classes Owned Locals Cache X Fit).
  - apply andb_false_iff in Bound; apply (@compile_scan_error_frame c path w l x s i e classes d index endValue Good Input).
    destruct Bound as [Order|End]; [right; apply Z.leb_gt,Order|left; apply Z.leb_gt,End].
Qed.
Print Assumptions compile_scan_result_frame.
End AguaLScanResultFrames.
