(** Every failing non-table-relative optimized store exits through ca_error.
    Index/value failures and bounds failure are covered despite value-first
    lowering; omitted checks are justified by ordinary source bounds facts. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64RegFrame X64RegisterExit AguaL AguaLTemps
  AguaLOperands AguaLLeafObservation AguaLErrorFacts AguaLCompileExpr AguaLExprFacts AguaLExprBinary
  AguaLGen AguaLGenObserve AguaLGenLea AguaLGenAlu AguaLGenContract AguaLGenCorrect AguaLGenLoad
  AguaLGenFramedErrorContract AguaLGenErrorFrames AguaLGenGuardFrames AguaLCompileContext AguaLCompileStores
  AguaLGenStoreValue AguaLGenStoreValueFrames AguaLStoreIndexPrimitive AguaLGenStoreIndex AguaLGenStore.
Import ListNotations X64Words X64 X64Parse X64RegFrame X64RegisterExit AguaLTemps
  AguaLOperands AguaLLeafObservation AguaLErrorFacts AguaLCompileExpr AguaLExprFacts AguaLExprBinary
  AguaLGen AguaLGenObserve AguaLGenLea AguaLGenAlu AguaLGenContract AguaLGenCorrect AguaLGenLoad
  AguaLGenFramedErrorContract AguaLGenErrorFrames AguaLGenGuardFrames AguaLCompileContext AguaLCompileStores
  AguaLGenStoreValue AguaLGenStoreValueFrames AguaLStoreIndexPrimitive AguaLGenStoreIndex AguaLGenStore.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLGenStoreErrorFrames.
Theorem dynamicSt_error c w l i ln bs ck src fr d n code :
  PoolPre c w l d i fr -> Layouts (exprContext c) i -> Analysis (genContext c) l ->
  AddressFree (fun r=>In r fr) ln -> load 8 (dmem d) (addr d ln)=Some n -> 0<=n<wordModulus ->
  (forall j,AguaL.evalE i l=AguaL.Ok j -> n<=U j) ->
  (forall j,AguaL.evalE i l=AguaL.Ok j -> ck=false -> U j<n) ->
  dynamicSt c ln bs ck i src fr=Some code -> RegExits code "ca_error"%string (fun r=>In r fr) d.
Proof.
  intros P LI Analysis LnFree Len Fit Failure Skip Code; unfold dynamicSt in Code.
  destruct (regOf (exprContext c) i) as [r|] eqn:Reg.
  - destruct fr as [|temp rest]; [discriminate|]; inversion Code; subst code.
    destruct (@simple_total i l (@regOf_simple (exprContext c) i r Reg)) as [j EI].
    assert (Checked : ck=true) by (destruct ck; [reflexivity|pose proof (Skip j EI eq_refl); pose proof (Failure j EI); lia]).
    assert (Index : regs d r=j) by (eapply regOf_ready; [exact Reg|eapply facts_simple;
      [exact (pool_source P)|eapply regOf_simple; exact Reg|exact EI]]).
    unfold indexedStore; rewrite Checked; apply reg_exits_suffix; eapply checkReg_exits;
      [exact Len|exact Fit|rewrite Index; apply Failure,EI].
  - destruct fr as [|x [|temp rest]]; try discriminate.
    destruct (gen (genContext c) i x (temp::rest)) as [ci|] eqn:GI; [|discriminate].
    inversion Code; subst code; destruct (AguaL.evalE i l) as [j|err] eqn:EI.
    + assert (Checked : ck=true) by (destruct ck; [reflexivity|pose proof (Skip j eq_refl eq_refl); pose proof (Failure j eq_refl); lia]).
      eapply reg_exits_prefix; [exact (@gen_correct (genContext c) w l i LI x (temp::rest) d j ci GI EI (pool_pre_cons P))|].
      intros mid V; split; [exact (rv_frame V)|]. unfold indexedStore; rewrite Checked; apply reg_exits_suffix; eapply checkReg_exits;
        [|exact Fit|rewrite (rv_value V); apply Failure; reflexivity].
      rewrite (rf_memory (rv_frame V)),(addr_regFrame (rv_frame V) LnFree); exact Len.
    + apply reg_exits_suffix; exact (@gen_error_correct (genContext c) w l i x (temp::rest) d ci err GI EI (pool_pre_cons P) LI Analysis).
Qed.
Theorem genStIndex_error c w l i ln bs mn ck src fr d n code :
  PoolPre c w l d i fr -> Layouts (exprContext c) i -> Analysis (genContext c) l ->
  AddressFree (fun r=>In r fr) ln -> load 8 (dmem d) (addr d ln)=Some n -> 0<=n<wordModulus -> Z.of_nat mn<=n ->
  (forall j,AguaL.evalE i l=AguaL.Ok j -> n<=U j) ->
  (forall j,AguaL.evalE i l=AguaL.Ok j -> ck=false -> U j<n) ->
  genStIndex c ln bs mn ck i src fr=Some code -> RegExits code "ca_error"%string (fun r=>In r fr) d.
Proof.
  intros P LI Analysis LnFree Len Fit Min Failure Skip Code; destruct i.
  { cbn [genStIndex] in Code; destruct (U w0 <? 2^28); [|discriminate].
    destruct fr as [|temp rest]; [discriminate|]. pose proof (Failure w0 eq_refl) as Bad.
    destruct ((U w0 <? Z.of_nat mn)||negb ck) eqn:Omit.
    - apply orb_true_iff in Omit; destruct Omit as [Small|Unchecked].
      + apply Z.ltb_lt in Small; lia.
      + apply negb_true_iff in Unchecked; pose proof (Skip w0 eq_refl Unchecked); lia.
    - inversion Code; subst code; eapply reg_exits_suffix with (code:=[Instruction (Cmp (Mem ln) (Imm (U w0)));jcc CBE "ca_error"%string]);
        eapply constant_check_exits; [exact Len|exact Fit|apply U_range|exact Bad]. }
  all: eapply dynamicSt_error;
    [exact P|exact LI|exact Analysis|exact LnFree|exact Len|exact Fit|exact Failure|exact Skip|exact Code].
Qed.
Theorem genSt_error c w l i e ln bs mn ck fr d n code :
  genSt c ln bs mn ck i e fr=Some code ->
  PoolPre c w l d i fr -> PoolPre c w l d e fr -> Layouts (exprContext c) i -> Layouts (exprContext c) e ->
  Analysis (genContext c) l -> AddressFree (fun r=>In r fr) ln ->
  load 8 (dmem d) (addr d ln)=Some n -> 0<=n<wordModulus -> Z.of_nat mn<=n ->
  (forall j v,AguaL.evalE i l=AguaL.Ok j -> AguaL.evalE e l=AguaL.Ok v -> n<=U j) ->
  (forall j,AguaL.evalE i l=AguaL.Ok j -> ck=false -> U j<n) ->
  RegExits code "ca_error"%string (fun r=>In r fr) d.
Proof.
  intros Code PI PV LI LV Analysis LnFree Len Fit Min Failure Skip.
  rewrite genSt_factor in Code; destruct (genStV c e fr) as [[[cv src] rest]|] eqn:GV; [|discriminate].
  cbn [obind] in Code; destruct (genStIndex c ln bs mn ck i src rest) as [ci|] eqn:GI; [|discriminate].
  inversion Code; subst code; destruct (AguaL.evalE e l) as [v|err] eqn:EV.
  - eapply reg_exits_prefix; [eapply genStV_correct; [exact GV|exact EV|exact PV|exact LV]|].
    intros mid V; split; [exact (stv_frame V)|].
    eapply reg_exits_weaken with (A:=fun r=>In r rest); [exact (stv_subset V)|].
    eapply genStIndex_error;
      [|exact LI|exact Analysis| | |exact Fit|exact Min| |exact Skip|exact GI].
    + eapply pool_pre_frame_sub; [exact PI|exact (stv_frame V)|exact (stv_subset V)|exact (stv_distinct V)].
    + eapply addressFree_mono; [exact (stv_subset V)|exact LnFree].
    + rewrite (rf_memory (stv_frame V)),(addr_regFrame (stv_frame V) LnFree); exact Len.
    + intros j EI; apply (Failure j v EI); reflexivity.
  - apply reg_exits_suffix; eapply genStV_error_frame; [exact GV|exact EV|exact PV|exact LV|exact Analysis].
Qed.
Print Assumptions genSt_error.
End AguaLGenStoreErrorFrames.
