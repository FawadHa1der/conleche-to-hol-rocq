(** Exact final Scan8 local write, with optional RSI tier-cache refresh. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Hoare X64Frames X64RegFrame X64FullFrame AguaL AguaLTier AguaLGenContract
  AguaLCompileExpr AguaLCompileContext AguaLCompileStmt AguaLLocalTarget AguaLLocalUpdate AguaLGenSet AguaLPlainSet AguaLCachedSet
  AguaLAssignmentCommand AguaLAllocationFacts AguaLAssignmentState.
Import ListNotations X64Words X64 X64Hoare X64Frames X64RegFrame X64FullFrame AguaLTier AguaLGenContract
  AguaLCompileExpr AguaLCompileContext AguaLCompileStmt AguaLLocalTarget AguaLLocalUpdate AguaLGenSet AguaLPlainSet AguaLCachedSet
  AguaLAssignmentCommand AguaLAllocationFacts AguaLAssignmentState.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLScanFinish.
Definition scanFinish c x := (if cachedVariable c x then tregSet else [])++[storeRax c x].
Theorem scanFinish_correct c x d v : AllocationGood c -> localOwned c x d -> regs d RAX=v ->
  Triple (scanFinish c x) (fun t=>t=d)
    (fun t=>AssignmentResult c x (AguaL.Const (W 0)) d v t /\ (cachedVariable c x=true -> regs t RSI=tierBit v)).
Proof.
  intros Good Owned Value; unfold scanFinish; destruct (cachedVariable c x) eqn:Cached.
  - eapply triple_bind; [apply tregSet_correct|].
    intros mid Cache; eapply triple_weaken; [intros t Eq; exact Eq| |eapply storeRax_correct].
    + intros t Store; split.
      * pose proof (@local_after_regFrame (oneReg RSI) c x d mid t v (rv_frame Cache) ltac:(unfold oneReg; discriminate) Store) as Update.
        eapply local_update_weaken with (A:=oneReg RSI) (B:=fun _=>False);
          [intros r R; right; right; split; [exact Cached|exact R]|intros q No; contradiction|exact Update].
      * intro IsCached; rewrite (full_regs (local_store_frame Store) RSI),(rv_value Cache),Value; [reflexivity|].
        apply allocation_tier_free; [exact Good|pose proof (@cached_variable_eq c x Cached); congruence].
    + rewrite (rf_regs (rv_frame Cache) RAX ltac:(unfold oneReg; discriminate)); exact Value.
    + eapply localOwned_regFrame; [exact (rv_frame Cache)|unfold oneReg; discriminate|exact Owned].
  - cbn [app]; eapply triple_weaken; [intros t Eq; exact Eq| |exact (@storeRax_correct c x d v Value Owned)].
    intros t Store; split; [apply local_store_update,Store|intro Impossible; congruence].
Qed.
Print Assumptions scanFinish_correct.
End AguaLScanFinish.
