(** Complete successful retDirect composition: remaining results first,
    first result in RAX last, and exact zero padding. All component effects
    are concrete instruction frames and all selectors are the pinned ones. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare X64Frames X64RegFrame X64FullFrame
  AguaL AguaLTemps AguaLGenContract AguaLGenErrorContract AguaLCompileContext AguaLCompileValues AguaLValueRefinement
  AguaLResultRegisters AguaLResultsContract AguaLReturnFallback AguaLDirectReturnContract AguaLDirectReturnCorrect
  AguaLDirectReturnFinish AguaLReturnInitial AguaLReturnFrames.
Import ListNotations X64Words X64 X64Hoare X64Frames X64RegFrame X64FullFrame
  AguaLTemps AguaLGenContract AguaLGenErrorContract AguaLCompileContext AguaLCompileValues AguaLValueRefinement
  AguaLResultRegisters AguaLResultsContract AguaLReturnFallback AguaLDirectReturnContract AguaLDirectReturnCorrect
  AguaLDirectReturnFinish AguaLReturnInitial AguaLReturnFrames.
Set Implicit Arguments.
Module AguaLDirectReturnAll.
Theorem directReturnCode_precise c w l d first es v vs budget : retOk (allocation c) (first::es) (resultCount c)=true ->
  AguaL.evalE first l=AguaL.Ok v -> AguaL.evalArgs es l=AguaL.Ok vs -> DirectPre c w l d first es (pool c) 1 budget ->
  Analysis (genContext c) l -> Triple (directReturnCode c first es (resultCount c)) (fun t=>t=d)
    (fun t=>DirectReturnResult c d (first::es) (v::vs) t).
Proof.
  intros Selected Head Tail P Analysis; destruct (@retOk_nonempty c first es (resultCount c) Selected) as [Max [Len Safe]].
  assert (Bounds : (1+List.length es<=resultCount c<=maxRes)%nat) by lia.
  pose proof (@evalArgs_length es l vs Tail) as Length.
  unfold directReturnCode; eapply triple_bind; [eapply retRegs_correct; [exact Tail|exact P]|].
  intros ds Rest; pose proof (@direct_return_frame c w l d ds first es vs budget Bounds Rest) as Before.
  pose proof (@valRax_refines c w l first (without RAX (retFree (pool c) 1 es)) ds budget
    (direct_final_rax_pre (direct_finished Rest)) Analysis) as Rax; rewrite Head in Rax.
  eapply triple_bind; [exact Rax|]. intros mid V.
  pose proof (@rax_return_frame c d ds mid first es v Before V) as Middle.
  eapply triple_weaken; [intros t Eq; exact Eq| |apply zeroRes_correct; cbn [List.length]; lia].
  intros t [Zero Values]; constructor.
  - eapply full_trans_same; [exact Before|eapply full_trans_same; [exact Middle|eapply zero_return_frame; [exact Bounds|exact Zero]]].
  - intros j J; unfold ResultAt; rewrite (proj2 (Nat.ltb_lt j maxRes) ltac:(lia)).
    destruct (Nat.lt_ge_cases j (List.length (first::es))) as [Earlier|Padding].
    + rewrite (rf_regs Zero (resReg j)); [|eapply result_before_zero; [exact Earlier|cbn [List.length]; lia]].
      destruct j as [|j].
      * cbn [nth resReg]; exact (result_value V).
      * rewrite (full_regs (result_frame V) (resReg (Datatypes.S j)));
          [|apply (@earlier_result_free_rax es (pool c) 1 (Datatypes.S j)); cbn [List.length] in Earlier; lia].
        change (regs ds (resReg (1+j))=nth j vs (W 0)).
        apply (direct_values Rest),nth_error_nth'; cbn [List.length] in Earlier; lia.
    + rewrite nth_overflow; [apply Values; cbn [List.length] in *; lia|cbn [List.length] in *; lia].
Qed.
Theorem directReturnCode_from_pre c w l d first es v vs budget : retOk (allocation c) (first::es) (resultCount c)=true ->
  AguaL.evalE first l=AguaL.Ok v -> AguaL.evalArgs es l=AguaL.Ok vs -> DirectPre c w l d first es (pool c) 1 budget ->
  Analysis (genContext c) l -> Triple (directReturnCode c first es (resultCount c)) (fun t=>t=d)
    (fun t=>ReturnResult c d (first::es) (v::vs) t).
Proof.
  intros Selected Head Tail P Analysis; eapply triple_weaken;
    [intros t Eq; exact Eq|intros t R; apply direct_result_as_return,R|
      eapply directReturnCode_precise; [exact Selected|exact Head|exact Tail|exact P|exact Analysis]].
Qed.
Theorem directReturnCode_correct c w l d first es v vs budget : retOk (allocation c) (first::es) (resultCount c)=true ->
  AguaL.evalE first l=AguaL.Ok v -> AguaL.evalArgs es l=AguaL.Ok vs -> ReturnAllPre c w l d (first::es) budget ->
  Analysis (genContext c) l -> Triple (directReturnCode c first es (resultCount c)) (fun t=>t=d)
    (fun t=>ReturnResult c d (first::es) (v::vs) t).
Proof.
  intros Selected Head Tail P Analysis; eapply directReturnCode_from_pre;
    [exact Selected|exact Head|exact Tail|eapply direct_initial; [exact P|exact Selected]|exact Analysis].
Qed.
Print Assumptions directReturnCode_from_pre.
Print Assumptions directReturnCode_correct.
End AguaLDirectReturnAll.
