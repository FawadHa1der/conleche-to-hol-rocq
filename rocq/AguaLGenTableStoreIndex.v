(** Exact table-relative store selector and successful index lowering. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64 X64Parse X64Hoare X64RegFrame
  AguaL AguaLCompilerLeaf AguaLOperands AguaLLeafObservation AguaLCompileExpr
  AguaLExprFacts AguaLExprBinary AguaLGen AguaLGenObserve AguaLGenLea AguaLGenAlu
  AguaLGenLoad AguaLGenContract AguaLGenCorrect AguaLGenReadPrimitive
  AguaLCompileContext AguaLCompileStores AguaLGenStoreValue AguaLWordStorePrimitive
  AguaLStoreGuards AguaLGenStoreIndex AguaLGenStore.
Import ListNotations X64Words X64 X64Parse X64Hoare X64RegFrame
  AguaLCompilerLeaf AguaLOperands AguaLLeafObservation AguaLCompileExpr
  AguaLExprFacts AguaLExprBinary AguaLGen AguaLGenObserve AguaLGenLea AguaLGenAlu
  AguaLGenLoad AguaLGenContract AguaLGenCorrect AguaLGenReadPrimitive
  AguaLCompileContext AguaLCompileStores AguaLGenStoreValue AguaLWordStorePrimitive
  AguaLStoreGuards AguaLGenStoreIndex AguaLGenStore.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLGenTableStoreIndex.
Definition tableTarget d off j := W (U (regs d R15)+Z.of_nat off+8*U j).
Definition dynamicStT c ln off ck i src fr := if Z.of_nat off <? 2^31 then
  match regOf (exprContext c) i with
  | Some r=>Some (checkReg ck r ln++[Instruction (Mov64 (Mem (tdesc r (Z.of_nat off))) src)])
  | None=>match fr with x::fr2=>option_map (fun ci=>ci++checkReg ck x ln++
      [Instruction (Mov64 (Mem (tdesc x (Z.of_nat off))) src)]) (gen (genContext c) i x fr2)
    | []=>None end end else None.
Definition genStTIndex c ln off mn ck i src fr := match i with
  | AguaL.Const k=>if Z.of_nat off+8*U k <? 2^31 then
      let body:=[Instruction (Mov64 (Mem (slot R15 (Z.of_nat off+8*U k))) src)] in
      if (U k <? Z.of_nat mn)||negb ck then Some body
      else Some ([Instruction (Cmp (Mem ln) (Imm (U k)));jcc CBE "ca_error"%string]++body)
    else None
  | _=>dynamicStT c ln off ck i src fr end.
Lemma genStT_factor c ln off mn ck i e fr : genStT c ln off mn ck i e fr=
  obind (genStV c e fr) (fun '(cv,src,fr1)=>option_map (fun ci=>cv++ci) (genStTIndex c ln off mn ck i src fr1)).
Proof.
  unfold genStT; destruct (genStV c e fr) as [[[cv src] fr1]|]; [|reflexivity].
  unfold obind; destruct i; cbn [genStTIndex].
  { destruct (Z.of_nat off+8*U w <? 2^31); [|reflexivity].
    destruct ((U w <? Z.of_nat mn)||negb ck); reflexivity. }
  all: unfold dynamicStT; destruct (Z.of_nat off <? 2^31); [|reflexivity];
    destruct (regOf (exprContext c) _) as [r|]; [reflexivity|destruct fr1 as [|x fr2];
      [reflexivity|destruct (gen (genContext c) _ x fr2); reflexivity]].
Qed.
Lemma tableTarget_frame A d t off j : RegFrame A d t -> ~A R15 -> tableTarget t off j=tableTarget d off j.
Proof. intros F T; unfold tableTarget; rewrite (rf_regs F R15 T); reflexivity. Qed.
Lemma table_const_address d off j : addr d (slot R15 (Z.of_nat off+8*U j))=tableTarget d off j.
Proof. unfold addr,slot,tableTarget; cbn [base index displacement]; rewrite Z.add_0_r,Z.add_assoc; reflexivity. Qed.
Lemma table_index_address d r off : addr d (tdesc r (Z.of_nat off))=tableTarget d off (regs d r).
Proof. reflexivity. Qed.
Theorem dynamicStT_correct c w l i ln off ck src fr d j n value code :
  AguaL.evalE i l=AguaL.Ok j -> PoolPre c w l d i fr -> Layouts (exprContext c) i ->
  AddressFree (fun r=>In r fr) ln -> OperandFree (fun r=>In r fr) src -> operandValue d src=Some value ->
  load 8 (dmem d) (addr d ln)=Some n -> 0<=n<wordModulus -> U j<n ->
  (exists old,load 8 (dmem d) (tableTarget d off j)=Some old) ->
  dynamicStT c ln off ck i src fr=Some code ->
  Triple code (fun t=>t=d) (fun t=>WordStoreResult (fun r=>In r fr) d (tableTarget d off j) value t).
Proof.
  intros Eval P Layout LnFree SrcFree Value Len Fit Bound Owned Code.
  unfold dynamicStT in Code; destruct (Z.of_nat off <? 2^31); [|discriminate].
  destruct (regOf (exprContext c) i) as [r|] eqn:Reg.
  - inversion Code; subst code.
    assert (Index : regs d r=j) by (eapply regOf_ready; [exact Reg|eapply facts_simple;
      [exact (pool_source P)|eapply regOf_simple; exact Reg|exact Eval]]).
    eapply triple_weaken with (Q:=fun t=>WordStoreResult noRegs d (tableTarget d off j) value t);
      [intros t Eq; exact Eq| |eapply guard_direct_store;
        [eapply checkReg_correct; [exact Len|exact Fit|rewrite Index; exact Bound]|rewrite table_index_address,Index; reflexivity|exact Value|exact Owned]].
    intros t Store; eapply word_store_weaken with (A:=noRegs); [intros q Impossible; exact (False_rect _ Impossible)|exact Store].
  - destruct fr as [|x rest]; [discriminate|].
    destruct (gen (genContext c) i x rest) as [ci|] eqn:Gen; [|discriminate].
    inversion Code; subst code; eapply triple_bind;
      [exact (@gen_correct (genContext c) w l i Layout x rest d j ci Gen Eval (pool_pre_cons P))|].
    intros mid V; eapply triple_weaken with (Q:=fun t=>WordStoreResult noRegs mid (tableTarget d off j) value t);
      [intros t Eq; exact Eq| |eapply guard_direct_store;
        [eapply checkReg_correct; [|exact Fit|rewrite (rv_value V); exact Bound]| | |]].
    + intros out Store; eapply word_store_weaken; [|eapply word_store_after_frame; [exact (rv_frame V)|exact Store]].
      intros q [Q|Impossible]; [exact Q|contradiction Impossible].
    + rewrite (rf_memory (rv_frame V)),(addr_regFrame (rv_frame V) LnFree); exact Len.
    + rewrite table_index_address,(rv_value V),(tableTarget_frame off j (rv_frame V) (pool_table P)); reflexivity.
    + rewrite (operand_regFrame src (rv_frame V) SrcFree); exact Value.
    + rewrite (rf_memory (rv_frame V)); exact Owned.
Qed.
Theorem genStTIndex_correct c w l i ln off mn ck src fr d j n value code :
  AguaL.evalE i l=AguaL.Ok j -> PoolPre c w l d i fr -> Layouts (exprContext c) i ->
  AddressFree (fun r=>In r fr) ln -> OperandFree (fun r=>In r fr) src -> operandValue d src=Some value ->
  load 8 (dmem d) (addr d ln)=Some n -> 0<=n<wordModulus -> U j<n ->
  (exists old,load 8 (dmem d) (tableTarget d off j)=Some old) ->
  genStTIndex c ln off mn ck i src fr=Some code ->
  Triple code (fun t=>t=d) (fun t=>WordStoreResult (fun r=>In r fr) d (tableTarget d off j) value t).
Proof.
  intros Eval P Layout LnFree SrcFree Value Len Fit Bound Owned Code; destruct i.
  { cbn [AguaL.evalE] in Eval; inversion Eval; subst j; cbn [genStTIndex] in Code.
    destruct (Z.of_nat off+8*U w0 <? 2^31); [|discriminate].
    destruct ((U w0 <? Z.of_nat mn)||negb ck).
    - inversion Code; subst code; eapply triple_weaken;
        [intros t Eq; exact Eq| |eapply direct_word_store; [apply table_const_address|exact Value|exact Owned]].
      intros t Store; eapply word_store_weaken with (A:=noRegs); [intros q Impossible; exact (False_rect _ Impossible)|exact Store].
    - inversion Code; subst code; eapply triple_weaken;
        [intros t Eq; exact Eq| |eapply guard_direct_store with (guard:=[Instruction (Cmp (Mem ln) (Imm (U w0)));jcc CBE "ca_error"%string]);
          [eapply constant_check_correct; [exact Len|split; [apply U_range|exact Bound]|exact (proj2 Fit)]|
           apply table_const_address|exact Value|exact Owned]].
      intros t Store; eapply word_store_weaken with (A:=noRegs); [intros q Impossible; exact (False_rect _ Impossible)|exact Store]. }
  all: eapply dynamicStT_correct;
    [exact Eval|exact P|exact Layout|exact LnFree|exact SrcFree|exact Value|exact Len|exact Fit|exact Bound|exact Owned|exact Code].
Qed.
Theorem genStT_correct c w l i e ln off mn ck fr d j value n code :
  genStT c ln off mn ck i e fr=Some code ->
  AguaL.evalE i l=AguaL.Ok j -> AguaL.evalE e l=AguaL.Ok value ->
  PoolPre c w l d i fr -> PoolPre c w l d e fr -> Layouts (exprContext c) i -> Layouts (exprContext c) e ->
  AddressFree (fun r=>In r fr) ln -> load 8 (dmem d) (addr d ln)=Some n -> 0<=n<wordModulus -> U j<n ->
  (exists old,load 8 (dmem d) (tableTarget d off j)=Some old) ->
  Triple code (fun t=>t=d) (fun t=>WordStoreResult (fun r=>In r fr) d (tableTarget d off j) value t).
Proof.
  intros Code EI EV PI PV LI LV LnFree Len Fit Bound Owned.
  rewrite genStT_factor in Code; destruct (genStV c e fr) as [[[cv src] rest]|] eqn:GV; [|discriminate].
  cbn [obind] in Code; destruct (genStTIndex c ln off mn ck i src rest) as [ci|] eqn:GI; [|discriminate].
  inversion Code; subst code; eapply triple_bind; [eapply genStV_correct; eauto|].
  intros mid V; rewrite <-(tableTarget_frame off j (stv_frame V) (pool_table PI)).
  eapply triple_weaken with (Q:=fun t=>WordStoreResult (fun r=>In r rest) mid (tableTarget mid off j) value t);
    [intros t Eq; exact Eq| |eapply genStTIndex_correct;
      [exact EI| |exact LI| |exact (stv_free V)|exact (stv_value V)| |exact Fit|exact Bound| |exact GI]].
  - intros out Store; eapply word_store_weaken; [|eapply word_store_after_frame; [exact (stv_frame V)|exact Store]].
    intros q [Q|Q]; [exact Q|apply (stv_subset V),Q].
  - eapply pool_pre_frame_sub; [exact PI|exact (stv_frame V)|exact (stv_subset V)|exact (stv_distinct V)].
  - eapply addressFree_mono; [exact (stv_subset V)|exact LnFree].
  - rewrite (rf_memory (stv_frame V)),(addr_regFrame (stv_frame V) LnFree); exact Len.
  - rewrite (rf_memory (stv_frame V)),(tableTarget_frame off j (stv_frame V) (pool_table PI)); exact Owned.
Qed.
Print Assumptions genStT_factor.
Print Assumptions genStT_correct.
End AguaLGenTableStoreIndex.
