(** Complete source-step success/error correspondence for the exact Scan8
    command, including source local representation and tier-cache state. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Hoare X64ExitHoare AguaL AguaLArrayMemory AguaLTier AguaLCompileExpr
  AguaLHeapView AguaLRomRead AguaLCompileContext AguaLCompileStmt AguaLAllocationFacts AguaLLocalTarget AguaLLocalState
  AguaLAssignmentCommand AguaLBulkByteSetup AguaLScanCode AguaLScanCommand.
Import ListNotations X64Words X64 X64Hoare X64ExitHoare AguaLArrayMemory AguaLTier AguaLCompileExpr AguaLHeapView AguaLRomRead
  AguaLCompileContext AguaLCompileStmt AguaLAllocationFacts AguaLLocalTarget AguaLLocalState AguaLAssignmentCommand
  AguaLBulkByteSetup AguaLScanCode AguaLScanCommand.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLScanRefinement.
Lemma scan_step_evaluated p run l x s i e classes index endValue : AguaL.evalE i l=AguaL.Ok index -> AguaL.evalE e l=AguaL.Ok endValue ->
  AguaL.step p run (AguaL.Scan8 x s i e classes) l=
    if (U index<=?U endValue) && (U endValue<=?sourceLength l s)
    then AguaL.Ok (AguaL.Normal,AguaL.setLoc l x (scanValue l s classes index endValue)) else AguaL.Error AguaL.OutOfBounds.
Proof. intros I E; cbn [AguaL.step]; rewrite I; cbn [AguaL.bind]; rewrite E; reflexivity. Qed.
Theorem compile_scan_error c path w l x s i e classes d index endValue : AllocationGood c ->
  ByteSetupInputs c w l d s i e index endValue -> (sourceLength l s<U endValue \/ U endValue<U index) ->
  Exits (compileS c path (AguaL.Scan8 x s i e classes)) "ca_error"%string (fun t=>t=d).
Proof.
  intros Good Input Bad; cbn [compileS]; apply exits_suffix; exact (@scan8Code_error c path w l s i e classes d index endValue Good Input Bad).
Qed.
Theorem compile_scan_result c path p run w l x s i e classes d index endValue : AllocationGood c ->
  AguaL.evalE i l=AguaL.Ok index -> AguaL.evalE e l=AguaL.Ok endValue -> ByteSetupInputs c w l d s i e index endValue ->
  List.length classes=256%nat -> BytesAt (dmem d) classes (descriptor d (romOffset (exprContext c) classes)) ->
  localOwned c x d -> LocalsAt c l d -> CachedTier (exprContext c) l d -> (x<localsCount c)%nat ->
  8*Z.of_nat (localsCount c)<=wordModulus ->
  match AguaL.step p run (AguaL.Scan8 x s i e classes) l with
  | AguaL.Ok (signal,l')=>signal=AguaL.Normal /\
      Triple (compileS c path (AguaL.Scan8 x s i e classes)) (fun t=>t=d)
        (fun t=>AssignmentResult c x (AguaL.Const (W 0)) d (scanValue l s classes index endValue) t /\
          LocalsAt c l' t /\ CachedTier (exprContext c) l' t)
  | AguaL.Error err=>err=AguaL.OutOfBounds /\ Exits (compileS c path (AguaL.Scan8 x s i e classes)) "ca_error"%string (fun t=>t=d)
  end.
Proof.
  intros Good I E Input Size Classes Owned Locals Cache X Fit; rewrite (@scan_step_evaluated p run l x s i e classes index endValue I E).
  destruct ((U index<=?U endValue) && (U endValue<=?sourceLength l s)) eqn:Bound; split; [reflexivity| |reflexivity|].
  - apply andb_true_iff in Bound; destruct Bound as [Order End]; apply Z.leb_le in Order,End.
    exact (@compile_scan_state c path w l x s i e classes d index endValue Good Input Order End Size Classes Owned Locals Cache X Fit).
  - apply andb_false_iff in Bound; apply (@compile_scan_error c path w l x s i e classes d index endValue Good Input).
    destruct Bound as [Order|End]; [right; apply Z.leb_gt,Order|left; apply Z.leb_gt,End].
Qed.
Print Assumptions compile_scan_result.
End AguaLScanRefinement.
