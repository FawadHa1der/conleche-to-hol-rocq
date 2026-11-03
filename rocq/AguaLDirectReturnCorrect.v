(** Structural simulation of exact retRegs for all direct-return value
    lists. retSafe preserves later source observations and retFree protects
    result registers already produced by earlier iterations. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare X64Frames X64RegFrame X64FullFrame X64Ownership
  AguaL AguaLGenContract AguaLCompileContext AguaLCompileValues AguaLGenInto AguaLValueRefinement
  AguaLRegisterArgsFacts AguaLResultRegisters AguaLDirectReturnFacts AguaLReturnObservations AguaLDirectReturnContract.
Import ListNotations X64Words X64 X64Hoare X64Frames X64RegFrame X64FullFrame X64Ownership
  AguaLGenContract AguaLCompileContext AguaLCompileValues AguaLGenInto AguaLValueRefinement
  AguaLRegisterArgsFacts AguaLResultRegisters AguaLDirectReturnFacts AguaLReturnObservations AguaLDirectReturnContract.
Set Implicit Arguments.
Module AguaLDirectReturnCorrect.
Lemma direct_saved_free c w l d first e es fr i budget : DirectPre c w l d first (e::es) fr i budget ->
  ~directRegisters (i+1) es (without (resReg i) fr) (resReg i).
Proof.
  intro P; pose proof (direct_start P); pose proof (direct_count P); cbn [List.length] in *.
  intros [[j [J Eq]]|[R|Scratch]].
  - assert (i=j) by (apply resReg_distinct; [lia|lia|exact Eq]); lia.
  - exact (@without_not_member (resReg i) fr R).
  - eapply (@positive_result_nonscratch i); [lia|exact Scratch].
Qed.
Theorem retRegs_correct es : forall c w l d first fr i budget vs,
  AguaL.evalArgs es l=AguaL.Ok vs -> DirectPre c w l d first es fr i budget ->
  Triple (retRegs c fr i es) (fun t=>t=d) (fun t=>DirectResult c w l d first es fr i budget vs t).
Proof.
  induction es as [|e es IH]; intros c w l d first fr i budget vs Eval P.
  - cbn [AguaL.evalArgs] in Eval; inversion Eval; subst vs; cbn [retRegs].
    eapply triple_weaken with (Q:=fun t=>t=d); [intros t Eq; exact Eq| |apply triple_nil].
    intros t Eq; subst t; constructor; [apply full_refl|cbn [retFree List.length]; rewrite Nat.add_0_r; exact P|
      intros j v V; destruct j; discriminate].
  - cbn [AguaL.evalArgs] in Eval; destruct (AguaL.evalE e l) as [v|err] eqn:E; [|discriminate].
    cbn [AguaL.bind] in Eval; destruct (AguaL.evalArgs es l) as [values|err] eqn:Es; [|discriminate].
    cbn [AguaL.bind] in Eval; inversion Eval; subst vs; cbn [retRegs].
    eapply triple_bind with (Q:=fun t=>ValueResult c d e (resReg i) (without (resReg i) fr) t v /\ Keeps d t).
    + eapply triple_keeps with (P:=fun t=>t=d); [reflexivity|eapply valInto_correct; [exact E|exact (direct_head_pre P)]].
    + intros ds [V K]; eapply triple_weaken; [intros t Eq; exact Eq| |eapply IH;
        [exact Es|eapply direct_tail_pre; [exact P|exact V|exact K]]].
      intros t Rest; pose proof (@direct_head_frame c w l d ds first e es fr i budget v P V) as HF.
      assert (SP : regs ds RSP=regs d RSP) by (apply (full_regs HF),return_value_stack; exact (proj1 (resReg_reserved i))).
      constructor.
      * eapply full_weaken; [| |eapply full_trans; [exact (result_frame V)|exact (direct_frame Rest)]].
        -- intros r [[[Eq|R]|Scratch]|[[j [J Eq]]|[R|Scratch]]].
           ++ left; exists i; split; [cbn [List.length]; lia|symmetry; exact Eq].
           ++ right; left; eapply without_member,R.
           ++ right; right; exact Scratch.
           ++ left; exists j; split; [cbn [List.length]; lia|exact Eq].
           ++ right; left; eapply without_member,R.
           ++ right; right; exact Scratch.
        -- intros q [Q|Q].
           ++ unfold valueMem,AguaLExprContract.AguaLExprContract.footprint,directMemory in *;
                cbn [AguaLCompileExpr.AguaLCompileExpr.localCount exprContext] in *.
              eapply AguaLTemps.AguaLTemps.temp_mono; [| |exact Q]; [lia|].
              cbn [AguaLTemps.AguaLTemps.tempsEs]; lia.
           ++ unfold directMemory in *; rewrite SP in Q.
              eapply AguaLTemps.AguaLTemps.temp_mono; [| |exact Q]; [lia|cbn [AguaLTemps.AguaLTemps.tempsEs]; lia].
      * cbn [retFree List.length]; replace (i+Datatypes.S (List.length es))%nat with (i+1+List.length es)%nat by lia.
        exact (direct_finished Rest).
      * intros j u J; destruct j as [|j].
        -- cbn [nth_error] in J; inversion J; subst u; rewrite Nat.add_0_r.
           rewrite (full_regs (direct_frame Rest) (resReg i) (direct_saved_free P)); exact (result_value V).
        -- cbn [nth_error] in J; replace (i+Datatypes.S j)%nat with (i+1+j)%nat by lia; apply (direct_values Rest),J.
Qed.
Print Assumptions retRegs_correct.
End AguaLDirectReturnCorrect.
