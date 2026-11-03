(** All genLd choices: folded constant displacement, local register index,
    and recursively generated index. The memory observation is a concrete
    payload load; source array views discharge it in the structural theorem. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64 X64Parse X64Hoare X64RegFrame
  AguaL AguaLCompilerLeaf AguaLOperands AguaLLeafObservation AguaLCompileExpr AguaLCompilerRead
  AguaLExprFacts AguaLExprBinary AguaLGen AguaLGenObserve AguaLGenLea AguaLGenAlu
  AguaLGenContract AguaLGenReadPrimitive AguaLGenReadBlocks.
Import ListNotations X64Words X64 X64Parse X64Hoare X64RegFrame
  AguaLCompilerLeaf AguaLOperands AguaLLeafObservation AguaLCompileExpr AguaLCompilerRead
  AguaLExprFacts AguaLExprBinary AguaLGen AguaLGenObserve AguaLGenLea AguaLGenAlu
  AguaLGenContract AguaLGenReadPrimitive AguaLGenReadBlocks.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLGenLoad.
Definition byteKind (isByte : bool) := if isByte then Read8 else Read64.
Lemma ldA_any isByte dst a : ldA isByte dst a=readAny (byteKind isByte) dst a.
Proof. destruct isByte; reflexivity. Qed.
Definition dynamicLd ctx ln bs isByte ck i (gi : GenF) dst fr := match regOf ctx i with
  | Some r=>Some (checkReg ck r ln++[movRM dst bs;ldA isByte dst (mbx dst r isByte)])
  | None=>match fr with t::_=>option_map (fun ci=>ci++checkReg ck dst ln++
      [movRM t bs;ldA isByte dst (mbx t dst isByte)]) (gi dst fr)
    | []=>None end end.
Lemma regOf_free ctx e r A : regOf ctx e=Some r -> RegSafe ctx e A -> ~A r.
Proof.
  destruct e; cbn [regOf]; intro E; try discriminate.
  cbn [RegSafe]; intro F; apply (F (RM (Reg r))).
  cbn [leafOperand simpleOp leafContext AguaLCompilerLeaf.allocation]; rewrite E; reflexivity.
Qed.
Lemma dynamic_indexed isByte ck idx temp dst ln bs :
  checkReg ck idx ln++[movRM temp bs;ldA isByte dst (mbx temp idx isByte)]=
    indexedCode ck (byteKind isByte) idx temp dst ln bs.
Proof. destruct isByte; reflexivity. Qed.
Theorem dynamicLd_correct c w l e i ln bs isByte ck : Correct c w l i ->
  forall dst fr d j n bp value code,
  AguaL.evalE i l=AguaL.Ok j -> Pre c w l d e dst fr ->
  Facts (core c) w l d i -> RegSafe (core c) i (allowed dst fr) ->
  AddressFree (allowed dst fr) ln -> AddressFree (allowed dst fr) bs ->
  load 8 (dmem d) (addr d ln)=Some n -> 0<=n<wordModulus -> U j<n ->
  load 8 (dmem d) (addr d bs)=Some (U bp) ->
  load (readWidth (byteKind isByte)) (dmem d) (readAddress (byteKind isByte) bp j)=Some (U value) ->
  dynamicLd (core c) ln bs isByte ck i (gen c i) dst fr=Some code ->
  Triple code (fun t=>t=d) (fun t=>RegValue (allowed dst fr) d t dst value).
Proof.
  intros IH dst fr d j n bp value code EI P FI SI LnFree BsFree Len Fit Bound Base Data Code.
  unfold dynamicLd in Code; destruct (regOf (core c) i) as [r|] eqn:Reg.
  - inversion Code; subst code.
    assert (Index : regs d r=j) by (eapply regOf_ready; [exact Reg|eapply facts_simple; [exact FI|eapply regOf_simple; exact Reg|exact EI]]).
    pose proof (@regOf_free (core c) i r (allowed dst fr) Reg SI) as Free.
    assert (Different : r<>dst) by (intro E; apply Free; subst r; unfold allowed; now left).
    rewrite dynamic_indexed; eapply triple_weaken;
      [intros t E; exact E| |eapply indexedCode_correct;
        [exact Different|exact Len|exact Fit|rewrite Index; exact Bound|exact Base|rewrite Index; exact Data]].
    intros t V; eapply rv_weaken; [|exact V]. unfold allowed; cbn [In]; intuition congruence.
  - destruct fr as [|temp rest]; [discriminate|].
    destruct (gen c i dst (temp::rest)) as [ci|] eqn:GI; [|discriminate].
    cbn [option_map] in Code; inversion Code; subst code.
    pose proof (IH dst (temp::rest) d j ci GI EI (pre_initial_child i P FI SI)) as Index.
    eapply triple_bind; [exact Index|]; intros di V.
    pose proof (pre_distinct P) as ND; inversion ND as [|? ? NotDst NDrest]; subst.
    assert (Different : dst<>temp) by (intro E; apply NotDst; left; symmetry; exact E).
    rewrite dynamic_indexed; eapply triple_weaken;
      [intros t E; exact E| |eapply indexedCode_correct;
        [exact Different| |exact Fit|rewrite (rv_value V); exact Bound| |]].
    + intros out R; constructor.
      * eapply frame_continue; [exact (rv_frame V)|exact (rv_frame R)|]. unfold allowed; cbn [In]; tauto.
      * exact (rv_value R).
    + rewrite (rf_memory (rv_frame V)),(addr_regFrame (rv_frame V) LnFree); exact Len.
    + rewrite (rf_memory (rv_frame V)),(addr_regFrame (rv_frame V) BsFree); exact Base.
    + rewrite (rf_memory (rv_frame V)),(rv_value V); exact Data.
Qed.
Theorem genLd_correct c w l e i ln bs isByte mn ck : Correct c w l i ->
  forall dst fr d j n bp value code,
  AguaL.evalE i l=AguaL.Ok j -> Pre c w l d e dst fr ->
  Facts (core c) w l d i -> RegSafe (core c) i (allowed dst fr) ->
  AddressFree (allowed dst fr) ln -> AddressFree (allowed dst fr) bs ->
  load 8 (dmem d) (addr d ln)=Some n -> 0<=n<wordModulus -> U j<n ->
  load 8 (dmem d) (addr d bs)=Some (U bp) ->
  load (readWidth (byteKind isByte)) (dmem d) (readAddress (byteKind isByte) bp j)=Some (U value) ->
  genLd (core c) ln bs isByte mn ck i (gen c i) dst fr=Some code ->
  Triple code (fun t=>t=d) (fun t=>RegValue (allowed dst fr) d t dst value).
Proof.
  intros IH dst fr d j n bp value code EI P FI SI LnFree BsFree Len Fit Bound Base Data Code.
  destruct i.
  { cbn [AguaL.evalE] in EI; inversion EI; subst j; cbn [genLd] in Code.
    destruct (U w0 <? 2^28) eqn:Small; [|discriminate].
    assert (Payload : load (readWidth (byteKind isByte)) (dmem d)
      (W (U bp+(if isByte then U w0 else 8*U w0)))=Some (U value)).
    { destruct isByte.
      - change (load 1 (dmem d) (W (U bp+1*U w0+0))=Some (U value)) in Data.
        rewrite Z.mul_1_l,Z.add_0_r in Data; exact Data.
      - change (load 8 (dmem d) (W (U bp+8*U w0+0))=Some (U value)) in Data.
        rewrite Z.add_0_r in Data; exact Data. }
    destruct ((U w0 <? Z.of_nat mn) || negb ck) eqn:Skip.
    - inversion Code; subst code; rewrite ldA_any.
      change (Triple (offsetCode (byteKind isByte) dst bs (if isByte then U w0 else 8*U w0))
        (fun t=>t=d) (fun t=>RegValue (allowed dst fr) d t dst value)).
      eapply triple_weaken; [intros t E; exact E| |eapply offsetCode_correct; eauto].
      intros t V; eapply rv_weaken; [apply one_allowed|exact V].
    - inversion Code; subst code; rewrite ldA_any.
      change (Triple ([Instruction (Cmp (Mem ln) (Imm (U w0)));jcc CBE "ca_error"%string]++
        offsetCode (byteKind isByte) dst bs (if isByte then U w0 else 8*U w0))
        (fun t=>t=d) (fun t=>RegValue (allowed dst fr) d t dst value)).
      eapply triple_bind; [eapply constant_check_correct; [exact Len|split; [apply U_range|exact Bound]|exact (proj2 Fit)]|].
      intros dg F; eapply triple_weaken; [intros t E; exact E| |eapply offsetCode_correct].
      + intros out V; constructor; [eapply frame_continue; [|exact (rv_frame V)|apply one_allowed]|exact (rv_value V)].
        eapply rf_weaken; [|exact F]; unfold noRegs; tauto.
      + rewrite (rf_memory F),(addr_noRegs _ F); exact Base.
      + rewrite (rf_memory F); exact Payload. }
  all: eapply dynamicLd_correct;
    [exact IH|exact EI|exact P|exact FI|exact SI|exact LnFree|exact BsFree|exact Len|exact Fit|exact Bound|exact Base|exact Data|exact Code].
Qed.
Print Assumptions genLd_correct.
End AguaLGenLoad.
