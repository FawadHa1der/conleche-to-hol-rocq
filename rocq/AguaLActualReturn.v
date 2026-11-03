(** Full Return refinement with the actual optimized tempsS reserve and
    frame. Direct returns require only tempsEs; the stack fallback uses its
    own argument slots. This contract fits the computed function frame. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare X64Frames X64RegFrame X64FullFrame X64BranchHoare X64JumpHoare X64ExitHoare
  AguaL AguaLTemps AguaLGenErrorContract AguaLCompileContext AguaLCompileValues AguaLCompileStmt AguaLArgsContract AguaLArgsErrors
  AguaLResultRegisters AguaLResultsContract AguaLReturnFallback AguaLDirectReturnContract AguaLReturnInitial AguaLReturnFrames
  AguaLDirectReturnAll AguaLDirectReturnAllErrors AguaLActualTemps.
Import ListNotations X64Words X64 X64Hoare X64Frames X64RegFrame X64FullFrame X64BranchHoare X64JumpHoare X64ExitHoare
  AguaLTemps AguaLGenErrorContract AguaLCompileContext AguaLCompileValues AguaLCompileStmt AguaLArgsContract AguaLArgsErrors
  AguaLResultRegisters AguaLResultsContract AguaLReturnFallback AguaLDirectReturnContract AguaLReturnInitial AguaLReturnFrames
  AguaLDirectReturnAll AguaLDirectReturnAllErrors AguaLActualTemps.
Set Implicit Arguments.
Module AguaLActualReturn.
Definition ActualReturnPre c w l d es budget := if retOk (allocation c) es (resultCount c) then
  match es with []=>True | first::rest=>DirectPre c w l d first rest (pool c) 1 budget end
  else ReturnPre c w l d es budget.
Definition actualReturnMem c d es := union (directMemory c d (tempsS (allocation c) (resultCount c) (AguaL.Return es)))
  (resultMemory c d 0 (resultCount c)).
Record ActualReturnResult c d es vs t : Prop := {
  actual_return_frame : FullFrame (returnRegs c) (actualReturnMem c d es) d t;
  actual_return_values : forall j,(j<resultCount c)%nat -> ResultAt c t j (nth j vs (W 0))
}.
Lemma direct_as_actual c d es vs t : retOk (allocation c) es (resultCount c)=true ->
  DirectReturnResult c d es vs t -> ActualReturnResult c d es vs t.
Proof.
  intros Selected R; constructor; [|exact (precise_return_values R)].
  unfold actualReturnMem; cbn [tempsS]; rewrite Selected; exact (precise_return_frame R).
Qed.
Lemma fallback_as_actual c d es vs t : retOk (allocation c) es (resultCount c)=false ->
  ReturnResult c d es vs t -> ActualReturnResult c d es vs t.
Proof.
  intros Selected R; constructor; [|exact (return_values R)].
  eapply full_weaken; [intros r Q; exact Q| |exact (return_frame R)].
  intros q [Q|Q]; [left|right; exact Q]; unfold directMemory; cbn [tempsS]; rewrite Selected.
  unfold argsRegion in Q; rewrite Nat.sub_0_r in Q; eapply temp_mono; [| |exact Q]; [lia|lia].
Qed.
Theorem compile_return_actual_correct c w l d path es vs budget : AguaL.evalArgs es l=AguaL.Ok vs ->
  ActualReturnPre c w l d es budget -> Analysis (genContext c) l ->
  BranchTriple (compileS c path (AguaL.Return es)) (returnLabel c) true (fun t=>t=d) (fun t=>ActualReturnResult c d es vs t).
Proof.
  intros Eval P Analysis; unfold ActualReturnPre in P; destruct (retOk (allocation c) es (resultCount c)) eqn:Selected.
  - destruct es as [|first es].
    + cbn [AguaL.evalArgs] in Eval; inversion Eval; subst vs.
      assert (Bound : (resultCount c<=maxRes)%nat) by (unfold retOk in Selected; apply Nat.leb_le,Selected).
      cbn [compileS]; unfold retDirect; rewrite Selected; eapply triple_branch; [|apply jump_branch].
      eapply triple_weaken; [intros t Eq; exact Eq| |apply zeroRes_correct; cbn; exact Bound].
      intros t [F Values]; constructor.
      * apply full_from_register; eapply rf_weaken; [|exact F].
        intros r [j [J Eq]]; right; right; right; exists j; repeat split; try lia; exact Eq.
      * intros j J; unfold ResultAt; rewrite (proj2 (Nat.ltb_lt j maxRes) ltac:(lia)),nth_overflow by (cbn; lia); apply Values; lia.
    + cbn [AguaL.evalArgs] in Eval; destruct (AguaL.evalE first l) as [v|err] eqn:Head; [|discriminate].
      cbn [AguaL.bind] in Eval; destruct (AguaL.evalArgs es l) as [values|err] eqn:Tail; [|discriminate].
      inversion Eval; subst vs; cbn [compileS]; rewrite (@retDirect_nonempty c first es (resultCount c) Selected).
      eapply triple_branch; [|apply jump_branch]. eapply triple_weaken;
        [intros t Eq; exact Eq|intros t R; apply direct_as_actual; [exact Selected|exact R]|
          eapply directReturnCode_precise; [exact Selected|exact Head|exact Tail|exact P|exact Analysis]].
  - eapply branch_weaken; [intros t Eq; exact Eq|intros t R; apply fallback_as_actual; [exact Selected|exact R]|
      eapply compile_return_fallback; [apply retDirect_none,Selected|exact Eval|exact P]].
Qed.
Theorem compile_return_actual_error c w l d path es err budget : AguaL.evalArgs es l=AguaL.Error err ->
  ActualReturnPre c w l d es budget -> Analysis (genContext c) l ->
  err=AguaL.OutOfBounds /\ Exits (compileS c path (AguaL.Return es)) "ca_error"%string (fun t=>t=d).
Proof.
  intros Error P Analysis; split; [eapply evalArgs_error_is_bounds; exact Error|].
  unfold ActualReturnPre in P; destruct (retOk (allocation c) es (resultCount c)) eqn:Selected.
  - destruct es as [|first es]; [discriminate|]; cbn [compileS]; rewrite (@retDirect_nonempty c first es (resultCount c) Selected).
    apply exits_suffix; eapply directReturnCode_error_from_pre; [exact Selected|exact Error|exact P|exact Analysis].
  - exact (proj2 (@compile_return_fallback_error c w l d path es err budget (@retDirect_none c es (resultCount c) Selected) Error P)).
Qed.
Theorem compile_return_actual_refines c w l d path es budget : ActualReturnPre c w l d es budget -> Analysis (genContext c) l ->
  match AguaL.evalArgs es l with
  | AguaL.Ok vs=>BranchTriple (compileS c path (AguaL.Return es)) (returnLabel c) true (fun t=>t=d) (fun t=>ActualReturnResult c d es vs t)
  | AguaL.Error err=>err=AguaL.OutOfBounds /\ Exits (compileS c path (AguaL.Return es)) "ca_error"%string (fun t=>t=d)
  end.
Proof.
  intros P Analysis; destruct (AguaL.evalArgs es l) as [vs|err] eqn:Eval.
  - eapply compile_return_actual_correct; [exact Eval|exact P|exact Analysis].
  - eapply compile_return_actual_error; [exact Eval|exact P|exact Analysis].
Qed.
Print Assumptions compile_return_actual_refines.
End AguaLActualReturn.
