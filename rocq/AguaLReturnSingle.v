(** A one-expression Return, including every retDirect selector, optimized
    or fallback valRax, zero padding, and source evaluation failure. *)
From Stdlib Require Import Lists.List Bool.Bool Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Hoare X64Frames X64RegFrame X64FullFrame X64BranchHoare X64JumpHoare X64ExitHoare
  AguaL AguaLTemps AguaLExprContract AguaLGenContract AguaLGenErrorContract AguaLBoundsOnly
  AguaLCompileContext AguaLCompileValues AguaLCompileStmt AguaLGenInto AguaLValueRefinement AguaLArgsContract
  AguaLResultRegisters AguaLResultsContract AguaLReturnFallback.
Import ListNotations X64Words X64 X64Parse X64Hoare X64Frames X64RegFrame X64FullFrame X64BranchHoare X64JumpHoare X64ExitHoare
  AguaLTemps AguaLGenContract AguaLGenErrorContract AguaLBoundsOnly
  AguaLCompileContext AguaLCompileValues AguaLCompileStmt AguaLGenInto AguaLValueRefinement AguaLArgsContract
  AguaLResultRegisters AguaLResultsContract AguaLReturnFallback.
Set Implicit Arguments.
Module AguaLReturnSingle.
Definition singleDirect c := (resultCount c<=?maxRes)%nat && (1<=?resultCount c)%nat.
Definition singleReturnValues c e := valRax c (without RAX (pool c)) e++zeroRes 1 (resultCount c-1).
Definition SingleReturnPre c w l d e budget := ReturnPre c w l d [e] budget /\
  AguaLGenContract.Pre (genContext c) w l d e RAX (without RAX (pool c)).
Lemma retDirect_single c e : retDirect c [e] (resultCount c)=if singleDirect c then Some (singleReturnValues c e) else None.
Proof.
  unfold retDirect,retOk,singleDirect,singleReturnValues; cbn [List.length retSafe retRegs retFree]; rewrite andb_true_r; reflexivity.
Qed.
Lemma single_direct_bounds c : singleDirect c=true -> (1<=resultCount c<=maxRes)%nat.
Proof. unfold singleDirect; rewrite andb_true_iff,!Nat.leb_le; lia. Qed.
Lemma single_rax_pre c w l d e budget : SingleReturnPre c w l d e budget -> RaxPre c w l d e (without RAX (pool c)) budget.
Proof. intros [[Args Layout] Gen]; split; [apply (args_pre_head Args)|exact Gen]. Qed.
Theorem singleReturnValues_correct c w l d e v budget : singleDirect c=true -> AguaL.evalE e l=AguaL.Ok v ->
  SingleReturnPre c w l d e budget -> Analysis (genContext c) l ->
  Triple (singleReturnValues c e) (fun t=>t=d) (fun t=>ReturnResult c d [e] [v] t).
Proof.
  intros Direct Eval P Analysis; pose proof (@single_direct_bounds c Direct) as Bounds.
  pose proof (@valRax_refines c w l e (without RAX (pool c)) d budget (single_rax_pre P) Analysis) as Value.
  rewrite Eval in Value; unfold singleReturnValues; eapply triple_bind; [exact Value|].
  intros ds V; eapply triple_weaken; [intros t Eq; exact Eq| |apply zeroRes_correct; lia].
  intros t [Zero ZeroValues]; constructor.
  - eapply full_trans_same.
    + eapply full_weaken; [| |exact (result_frame V)].
      * intros r [[Eq|Pool]|Scratch].
        -- right; left; unfold scratch; left; symmetry; exact Eq.
        -- left; eapply without_member,Pool.
        -- right; left; exact Scratch.
      * intros q Q; left; eapply args_region_head; exact Q.
    + apply full_from_register; eapply rf_weaken; [|exact Zero].
      intros r [j [J Eq]]; right; right; right; exists j; repeat split; try lia; exact Eq.
  - intros j J; unfold ResultAt; rewrite (proj2 (Nat.ltb_lt j maxRes) ltac:(lia)).
    destruct j as [|j].
    + cbn [nth resReg]; rewrite (rf_regs Zero RAX); [exact (result_value V)|].
      change (~resultRegs 1 (resultCount c-1) (resReg 0)); apply (@earlier_result_free 0 (resultCount c-1)); lia.
    + rewrite nth_overflow by (cbn [List.length]; lia); apply ZeroValues; lia.
Qed.
Theorem compile_return_single c w l d path e v budget : AguaL.evalE e l=AguaL.Ok v ->
  SingleReturnPre c w l d e budget -> Analysis (genContext c) l ->
  BranchTriple (compileS c path (AguaL.Return [e])) (returnLabel c) true (fun t=>t=d) (fun t=>ReturnResult c d [e] [v] t).
Proof.
  intros Eval P Analysis; destruct (singleDirect c) eqn:Direct.
  - cbn [compileS]; rewrite retDirect_single,Direct; eapply triple_branch;
      [eapply singleReturnValues_correct; [exact Direct|exact Eval|exact P|exact Analysis]|apply jump_branch].
  - eapply compile_return_fallback.
    + rewrite retDirect_single,Direct; reflexivity.
    + cbn [AguaL.evalArgs]; rewrite Eval; reflexivity.
    + exact (proj1 P).
Qed.
Theorem compile_return_single_error c w l d path e err budget : AguaL.evalE e l=AguaL.Error err ->
  SingleReturnPre c w l d e budget -> Analysis (genContext c) l ->
  err=AguaL.OutOfBounds /\ Exits (compileS c path (AguaL.Return [e])) "ca_error"%string (fun t=>t=d).
Proof.
  intros Error P Analysis; destruct (singleDirect c) eqn:Direct.
  - split; [eapply evalE_error_is_bounds; exact Error|]. cbn [compileS]; rewrite retDirect_single,Direct; apply exits_suffix.
    unfold singleReturnValues; apply exits_suffix.
    pose proof (@valRax_refines c w l e (without RAX (pool c)) d budget (single_rax_pre P) Analysis) as Value.
    rewrite Error in Value; exact (proj2 Value).
  - eapply compile_return_fallback_error.
    + rewrite retDirect_single,Direct; reflexivity.
    + cbn [AguaL.evalArgs]; rewrite Error; reflexivity.
    + exact (proj1 P).
Qed.
Print Assumptions compile_return_single.
Print Assumptions compile_return_single_error.
End AguaLReturnSingle.
