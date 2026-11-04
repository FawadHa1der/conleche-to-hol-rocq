(** Optimized ordinary read failures. Constant and direct-register shortcuts
    are covered; recursive index failures propagate before the guard. Bounds
    facts and skipped-check safety are source arithmetic, not machine premises. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64RegFrame X64RegisterExit AguaL AguaLTemps
  AguaLOperands AguaLLeafObservation AguaLErrorFacts AguaLCompileExpr AguaLExprFacts AguaLExprBinary
  AguaLGen AguaLGenObserve AguaLGenLea AguaLGenAlu AguaLGenContract AguaLGenCorrect AguaLGenLoad
  AguaLGenFramedErrorContract AguaLGenGuardFrames.
Import ListNotations X64Words X64 X64Parse X64RegFrame X64RegisterExit AguaLTemps
  AguaLOperands AguaLLeafObservation AguaLErrorFacts AguaLCompileExpr AguaLExprFacts AguaLExprBinary
  AguaLGen AguaLGenObserve AguaLGenLea AguaLGenAlu AguaLGenContract AguaLGenCorrect AguaLGenLoad
  AguaLGenFramedErrorContract AguaLGenGuardFrames.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLGenLoadErrorFrames.
Theorem dynamicLd_error c w l root i ln bs isByte ck : FramedErrorCorrect c w l i ->
  forall dst fr d n code,Pre c w l d root dst fr -> Layouts (core c) i -> Analysis c l ->
  Facts (core c) w l d i -> RegSafe (core c) i (allowed dst fr) -> AddressFree (allowed dst fr) ln ->
  load 8 (dmem d) (addr d ln)=Some n -> 0<=n<wordModulus ->
  (forall j,AguaL.evalE i l=AguaL.Ok j -> n<=U j) ->
  (forall j,AguaL.evalE i l=AguaL.Ok j -> ck=false -> U j<n) ->
  dynamicLd (core c) ln bs isByte ck i (gen c i) dst fr=Some code ->
  RegExits code "ca_error"%string (allowed dst fr) d.
Proof.
  intros IH dst fr d n code P LI Analysis FI SI LnFree Len Fit Failure Skip Code.
  unfold dynamicLd in Code; destruct (regOf (core c) i) as [r|] eqn:Reg.
  - inversion Code; subst code.
    destruct (@simple_total i l (@regOf_simple (core c) i r Reg)) as [j EI].
    assert (Checked : ck=true) by (destruct ck; [reflexivity|pose proof (Skip j EI eq_refl); pose proof (Failure j EI); lia]).
    assert (Index : regs d r=j) by (eapply regOf_ready; [exact Reg|eapply facts_simple; [exact FI|eapply regOf_simple; exact Reg|exact EI]]).
    rewrite Checked; apply reg_exits_suffix; eapply checkReg_exits; [exact Len|exact Fit|rewrite Index; apply Failure,EI].
  - destruct fr as [|temp rest]; [discriminate|].
    destruct (gen c i dst (temp::rest)) as [ci|] eqn:GI; [|discriminate].
    cbn [option_map] in Code; inversion Code; subst code.
    assert (PI : Pre c w l d i dst (temp::rest)) by (exact (pre_initial_child i P FI SI)).
    destruct (AguaL.evalE i l) as [j|err] eqn:EI.
    + assert (Checked : ck=true) by (destruct ck; [reflexivity|pose proof (Skip j eq_refl eq_refl); pose proof (Failure j eq_refl); lia]).
      rewrite Checked; eapply reg_exits_prefix; [exact (@gen_correct c w l i LI dst (temp::rest) d j ci GI EI PI)|].
      intros di V; split; [exact (rv_frame V)|]. apply reg_exits_suffix; eapply checkReg_exits; [|exact Fit|rewrite (rv_value V); apply Failure; reflexivity].
      rewrite (rf_memory (rv_frame V)),(addr_regFrame (rv_frame V) LnFree); exact Len.
    + apply reg_exits_suffix; eapply IH; [exact GI|exact EI|exact PI|exact LI|exact Analysis].
Qed.
Theorem genLd_error c w l root i ln bs isByte mn ck : FramedErrorCorrect c w l i ->
  forall dst fr d n code,Pre c w l d root dst fr -> Layouts (core c) i -> Analysis c l ->
  Facts (core c) w l d i -> RegSafe (core c) i (allowed dst fr) -> AddressFree (allowed dst fr) ln ->
  load 8 (dmem d) (addr d ln)=Some n -> 0<=n<wordModulus -> Z.of_nat mn<=n ->
  (forall j,AguaL.evalE i l=AguaL.Ok j -> n<=U j) ->
  (forall j,AguaL.evalE i l=AguaL.Ok j -> ck=false -> U j<n) ->
  genLd (core c) ln bs isByte mn ck i (gen c i) dst fr=Some code ->
  RegExits code "ca_error"%string (allowed dst fr) d.
Proof.
  intros IH dst fr d n code P LI Analysis FI SI LnFree Len Fit Min Failure Skip Code.
  destruct i.
  { cbn [genLd] in Code; destruct (U w0 <? 2^28); [|discriminate].
    pose proof (Failure w0 eq_refl) as Bad.
    destruct ((U w0 <? Z.of_nat mn) || negb ck) eqn:Omit.
    - apply orb_true_iff in Omit; destruct Omit as [Small|Unchecked].
      + apply Z.ltb_lt in Small; lia.
      + apply negb_true_iff in Unchecked; pose proof (Skip w0 eq_refl Unchecked); lia.
    - inversion Code; subst code; eapply reg_exits_suffix with (code:=[Instruction (Cmp (Mem ln) (Imm (U w0)));jcc CBE "ca_error"%string]); eapply constant_check_exits;
        [exact Len|exact Fit|apply U_range|exact Bad]. }
  all: eapply dynamicLd_error;
    [exact IH|exact P|exact LI|exact Analysis|exact FI|exact SI|exact LnFree|exact Len|exact Fit|exact Failure|exact Skip|exact Code].
Qed.
Print Assumptions genLd_error.
End AguaLGenLoadErrorFrames.
