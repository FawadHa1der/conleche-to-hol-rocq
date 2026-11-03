(** The table-relative array optimization, including constant folding and
    register/computed indices. Address wraparound is proved explicitly. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Hoare X64RegFrame
  AguaL AguaLCompilerLeaf AguaLOperands AguaLLeafObservation AguaLCompileExpr AguaLCompilerRead
  AguaLHeapView AguaLExprFacts AguaLExprBinary AguaLGen AguaLGenObserve AguaLGenLea AguaLGenAlu
  AguaLGenContract AguaLGenReadPrimitive AguaLGenReadBlocks AguaLGenLoad.
Import ListNotations X64Words X64 X64Parse X64Hoare X64RegFrame
  AguaLCompilerLeaf AguaLOperands AguaLLeafObservation AguaLCompileExpr AguaLCompilerRead
  AguaLHeapView AguaLExprFacts AguaLExprBinary AguaLGen AguaLGenObserve AguaLGenLea AguaLGenAlu
  AguaLGenContract AguaLGenReadPrimitive AguaLGenReadBlocks AguaLGenLoad.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLGenTableRead.
Lemma table_index_address d r off :
  addr d (tdesc r off)=readAddress Read64 (descriptor d off) (regs d r).
Proof.
  unfold descriptor,tdesc,slot,addr,readAddress; cbn [base index displacement readScale readDisp scaleZ].
  rewrite Z.add_0_r,U_W,W_add_mod; apply (f_equal W); ring.
Qed.
Lemma table_constant_address d off j :
  addr d (slot R15 (off+8*U j))=readAddress Read64 (descriptor d off) j.
Proof.
  unfold descriptor,slot,addr,readAddress; cbn [base index displacement readScale readDisp scaleZ].
  rewrite !Z.add_0_r,U_W,W_add_mod; apply (f_equal W); ring.
Qed.
Definition tableIndexedCode ck idx dst ln off := checkReg ck idx ln++[movRM dst (tdesc idx off)].
Theorem tableIndexed_correct ck idx dst ln off d n bp value :
  load 8 (dmem d) (addr d ln)=Some n -> 0<=n<wordModulus -> U (regs d idx)<n ->
  bp=descriptor d off -> load 8 (dmem d) (readAddress Read64 bp (regs d idx))=Some (U value) ->
  Triple (tableIndexedCode ck idx dst ln off) (fun t=>t=d)
    (fun t=>RegValue (oneReg dst) d t dst value).
Proof.
  intros Len Fit Bound Base Data; unfold tableIndexedCode.
  eapply triple_bind; [eapply checkReg_correct; [exact Len|exact Fit|exact Bound]|].
  intros dg F; change (Triple [readAny Read64 dst (tdesc idx off)] (fun t=>t=dg)
    (fun t=>RegValue (oneReg dst) d t dst value)).
  eapply triple_weaken; [intros t E; exact E| |eapply readAny_correct].
  - intros out V; constructor; [eapply frame_continue; [|exact (rv_frame V)|auto]|exact (rv_value V)].
    eapply rf_weaken; [|exact F]; unfold noRegs; tauto.
  - rewrite (rf_memory F),(addr_noRegs _ F),table_index_address,<-Base; exact Data.
Qed.
Definition dynamicTable ctx ln off ck i (gi : GenF) dst fr := match regOf ctx i with
  | Some r=>Some (tableIndexedCode ck r dst ln off)
  | None=>option_map (fun ci=>ci++tableIndexedCode ck dst dst ln off) (gi dst fr) end.
Theorem dynamicTable_correct c w l e i ln off ck : Correct c w l i ->
  forall dst fr d j n bp value code,
  AguaL.evalE i l=AguaL.Ok j -> Pre c w l d e dst fr ->
  Facts (core c) w l d i -> RegSafe (core c) i (allowed dst fr) ->
  AddressFree (allowed dst fr) ln -> load 8 (dmem d) (addr d ln)=Some n ->
  0<=n<wordModulus -> U j<n -> bp=descriptor d off ->
  load 8 (dmem d) (readAddress Read64 bp j)=Some (U value) ->
  dynamicTable (core c) ln off ck i (gen c i) dst fr=Some code ->
  Triple code (fun t=>t=d) (fun t=>RegValue (allowed dst fr) d t dst value).
Proof.
  intros IH dst fr d j n bp value code EI P FI SI LnFree Len Fit Bound Base Data Code.
  unfold dynamicTable in Code; destruct (regOf (core c) i) as [r|] eqn:Reg.
  - inversion Code; subst code.
    assert (Index : regs d r=j) by (eapply regOf_ready; [exact Reg|eapply facts_simple; [exact FI|eapply regOf_simple; exact Reg|exact EI]]).
    eapply triple_weaken; [intros t E; exact E| |eapply tableIndexed_correct;
      [exact Len|exact Fit|rewrite Index; exact Bound|exact Base|rewrite Index; exact Data]].
    intros t V; eapply rv_weaken; [apply one_allowed|exact V].
  - destruct (gen c i dst fr) as [ci|] eqn:GI; [|discriminate].
    cbn [option_map] in Code; inversion Code; subst code.
    pose proof (IH dst fr d j ci GI EI (pre_initial_child i P FI SI)) as Index.
    eapply triple_bind; [exact Index|]; intros di V.
    eapply triple_weaken; [intros t E; exact E| |eapply tableIndexed_correct;
      [|exact Fit|rewrite (rv_value V); exact Bound| |]].
    + intros out R; constructor; [eapply frame_continue; [exact (rv_frame V)|exact (rv_frame R)|apply one_allowed]|exact (rv_value R)].
    + rewrite (rf_memory (rv_frame V)),(addr_regFrame (rv_frame V) LnFree); exact Len.
    + rewrite (descriptor_regFrame _ (rv_frame V) (pre_table_reg P)); exact Base.
    + rewrite (rf_memory (rv_frame V)),(rv_value V); exact Data.
Qed.
Theorem genLdT_correct c w l e i ln off mn ck : Correct c w l i ->
  forall dst fr d j n bp value code,
  AguaL.evalE i l=AguaL.Ok j -> Pre c w l d e dst fr ->
  Facts (core c) w l d i -> RegSafe (core c) i (allowed dst fr) ->
  AddressFree (allowed dst fr) ln -> load 8 (dmem d) (addr d ln)=Some n ->
  0<=n<wordModulus -> U j<n -> bp=descriptor d (Z.of_nat off) ->
  load 8 (dmem d) (readAddress Read64 bp j)=Some (U value) ->
  genLdT (core c) ln off mn ck i (gen c i) dst fr=Some code ->
  Triple code (fun t=>t=d) (fun t=>RegValue (allowed dst fr) d t dst value).
Proof.
  intros IH dst fr d j n bp value code EI P FI SI LnFree Len Fit Bound Base Data Code.
  destruct i.
  { cbn [AguaL.evalE] in EI; inversion EI; subst j; cbn [genLdT] in Code.
    destruct (Z.of_nat off+8*U w0 <? 2^31); [|discriminate].
    assert (Payload : load 8 (dmem d) (addr d (slot R15 (Z.of_nat off+8*U w0)))=Some (U value))
      by (rewrite table_constant_address,<-Base; exact Data).
    destruct ((U w0 <? Z.of_nat mn) || negb ck).
    - inversion Code; subst code; change (Triple [readAny Read64 dst (slot R15 (Z.of_nat off+8*U w0))]
        (fun t=>t=d) (fun t=>RegValue (allowed dst fr) d t dst value)).
      eapply triple_weaken; [intros t E; exact E| |eapply readAny_correct; exact Payload].
      intros t V; eapply rv_weaken; [apply one_allowed|exact V].
    - inversion Code; subst code.
      eapply triple_bind with (a:=[Instruction (Cmp (Mem ln) (Imm (U w0)));jcc CBE "ca_error"%string]);
        [eapply constant_check_correct; [exact Len|split; [apply U_range|exact Bound]|exact (proj2 Fit)]|].
      intros dg F; change (Triple [readAny Read64 dst (slot R15 (Z.of_nat off+8*U w0))]
        (fun t=>t=dg) (fun t=>RegValue (allowed dst fr) d t dst value)).
      eapply triple_weaken; [intros t E; exact E| |eapply readAny_correct].
      + intros out V; constructor; [eapply frame_continue; [|exact (rv_frame V)|apply one_allowed]|exact (rv_value V)].
        eapply rf_weaken; [|exact F]; unfold noRegs; tauto.
      + rewrite (rf_memory F),(addr_noRegs _ F); exact Payload. }
  all: cbn [genLdT] in Code; destruct (Z.of_nat off <? 2^31); [|discriminate].
  all: eapply dynamicTable_correct;
    [exact IH|exact EI|exact P|exact FI|exact SI|exact LnFree|exact Len|exact Fit|exact Bound|exact Base|exact Data|exact Code].
Qed.
Print Assumptions genLdT_correct.
End AguaLGenTableRead.
