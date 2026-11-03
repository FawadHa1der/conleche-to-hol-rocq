(** Successful index lowering for the exact optimized genSt selector. Values
    are already operands, and all writes are the concrete eight-byte store. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64 X64Parse X64Hoare X64RegFrame
  AguaL AguaLCompilerLeaf AguaLOperands AguaLLeafObservation AguaLCompileExpr
  AguaLExprFacts AguaLExprBinary AguaLGen AguaLGenObserve AguaLGenLea AguaLGenAlu
  AguaLGenLoad AguaLGenContract AguaLGenCorrect AguaLGenReadPrimitive
  AguaLCompileContext AguaLCompileStores AguaLGenStoreValue AguaLWordStorePrimitive
  AguaLStoreGuards AguaLStoreIndexPrimitive.
Import ListNotations X64Words X64 X64Parse X64Hoare X64RegFrame
  AguaLCompilerLeaf AguaLOperands AguaLLeafObservation AguaLCompileExpr
  AguaLExprFacts AguaLExprBinary AguaLGen AguaLGenObserve AguaLGenLea AguaLGenAlu
  AguaLGenLoad AguaLGenContract AguaLGenCorrect AguaLGenReadPrimitive
  AguaLCompileContext AguaLCompileStores AguaLGenStoreValue AguaLWordStorePrimitive
  AguaLStoreGuards AguaLStoreIndexPrimitive.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLGenStoreIndex.
Definition dynamicSt c ln bs ck i src fr := match regOf (exprContext c) i with
  | Some r=>match fr with t::_=>Some (indexedStore ck r t ln bs src)|[]=>None end
  | None=>match fr with x::t::fr2=>option_map (fun ci=>ci++indexedStore ck x t ln bs src)
      (gen (genContext c) i x (t::fr2))|_=>None end end.
Definition genStIndex c ln bs mn ck i src fr := match i with
  | AguaL.Const k=>if U k <? 2^28 then match fr with
    | t::_=>let body:=[movRM t bs;Instruction (Mov64 (Mem (slot t (8*U k))) src)] in
      if (U k <? Z.of_nat mn)||negb ck then Some body
      else Some ([Instruction (Cmp (Mem ln) (Imm (U k)));jcc CBE "ca_error"%string]++body)
    | []=>None end else None
  | _=>dynamicSt c ln bs ck i src fr end.
Lemma genSt_factor c ln bs mn ck i e fr : genSt c ln bs mn ck i e fr=
  obind (genStV c e fr) (fun '(cv,src,fr1)=>option_map (fun ci=>cv++ci) (genStIndex c ln bs mn ck i src fr1)).
Proof.
  unfold genSt; destruct (genStV c e fr) as [[[cv src] fr1]|]; [|reflexivity].
  unfold obind; destruct i; cbn [genStIndex dynamicSt indexedStore].
  { destruct (U w <? 2^28); [destruct fr1 as [|t fr2]; [reflexivity|]|reflexivity].
    destruct ((U w <? Z.of_nat mn)||negb ck); reflexivity. }
  all: unfold dynamicSt,indexedStore; destruct (regOf (exprContext c) _) as [r|];
    [destruct fr1; reflexivity|destruct fr1 as [|x [|t fr2]]; try reflexivity;
      destruct (gen (genContext c) _ x (t::fr2)); reflexivity].
Qed.
Lemma addressFree_mono A B a : (forall r,A r -> B r) -> AddressFree B a -> AddressFree A a.
Proof. intros Sub [Base Index]; split; [auto|destruct (index a) as [[r sc]|]; auto]. Qed.
Theorem dynamicSt_correct c w l i ln bs ck src fr d j n bp value code :
  AguaL.evalE i l=AguaL.Ok j -> PoolPre c w l d i fr -> Layouts (exprContext c) i ->
  AddressFree (fun r=>In r fr) ln -> AddressFree (fun r=>In r fr) bs ->
  OperandFree (fun r=>In r fr) src -> operandValue d src=Some value ->
  load 8 (dmem d) (addr d ln)=Some n -> 0<=n<wordModulus -> U j<n ->
  load 8 (dmem d) (addr d bs)=Some (U bp) ->
  (exists old,load 8 (dmem d) (W (U bp+8*U j))=Some old) ->
  dynamicSt c ln bs ck i src fr=Some code ->
  Triple code (fun t=>t=d) (fun t=>WordStoreResult (fun r=>In r fr) d (W (U bp+8*U j)) value t).
Proof.
  intros Eval P Layout LnFree BsFree SrcFree Value Len Fit Bound Base Owned Code.
  unfold dynamicSt in Code; destruct (regOf (exprContext c) i) as [r|] eqn:Reg.
  - destruct fr as [|temp rest]; [discriminate|]; inversion Code; subst code.
    assert (Index : regs d r=j) by (eapply regOf_ready; [exact Reg|eapply facts_simple;
      [exact (pool_source P)|eapply regOf_simple; exact Reg|exact Eval]]).
    pose proof (@regOf_free (exprContext c) i r (fun q=>In q (temp::rest)) Reg (pool_registers P)) as Free.
    assert (Different : r<>temp) by (intro Eq; apply Free; subst r; now left).
    rewrite <-Index; eapply triple_weaken;
      [intros t Eq; exact Eq| |eapply indexed_store_correct;
        [exact Different|exact Len|exact Fit|rewrite Index; exact Bound|exact Base|exact Value| |rewrite Index; exact Owned]].
    + intros t Store; eapply word_store_weaken; [|exact Store]. unfold oneReg; intros q Eq; subst q; now left.
    + eapply operandFree_mono; [|exact SrcFree]. unfold oneReg; intros q Eq; subst q; now left.
  - destruct fr as [|x [|temp rest]]; try discriminate.
    destruct (gen (genContext c) i x (temp::rest)) as [ci|] eqn:Gen; [|discriminate].
    inversion Code; subst code; eapply triple_bind;
      [exact (@gen_correct (genContext c) w l i Layout x (temp::rest) d j ci Gen Eval (pool_pre_cons P))|].
    intros mid V; pose proof (pool_distinct P) as ND; inversion ND as [|? ? NotX NDtail]; subst.
    assert (Different : x<>temp) by (intro Eq; apply NotX; subst x; now left).
    eapply triple_weaken with (Q:=fun t=>WordStoreResult (oneReg temp) mid (W (U bp+8*U (regs mid x))) value t);
      [intros t Eq; exact Eq| |eapply indexed_store_correct;
        [exact Different| |exact Fit|rewrite (rv_value V); exact Bound| | | |]].
    + intros out Store; rewrite (rv_value V) in Store; eapply word_store_weaken;
        [|eapply word_store_after_frame; [exact (rv_frame V)|exact Store]].
      unfold regUnion,allowed,oneReg; intros q [Q|Eq]; [exact Q|subst q; now right; left].
    + rewrite (rf_memory (rv_frame V)),(addr_regFrame (rv_frame V) LnFree); exact Len.
    + rewrite (rf_memory (rv_frame V)),(addr_regFrame (rv_frame V) BsFree); exact Base.
    + rewrite (operand_regFrame src (rv_frame V) SrcFree); exact Value.
    + eapply operandFree_mono; [|exact SrcFree]. unfold oneReg; intros q Eq; subst q; now right; left.
    + rewrite (rf_memory (rv_frame V)),(rv_value V); exact Owned.
Qed.
Theorem genStIndex_correct c w l i ln bs mn ck src fr d j n bp value code :
  AguaL.evalE i l=AguaL.Ok j -> PoolPre c w l d i fr -> Layouts (exprContext c) i ->
  AddressFree (fun r=>In r fr) ln -> AddressFree (fun r=>In r fr) bs ->
  OperandFree (fun r=>In r fr) src -> operandValue d src=Some value ->
  load 8 (dmem d) (addr d ln)=Some n -> 0<=n<wordModulus -> U j<n ->
  load 8 (dmem d) (addr d bs)=Some (U bp) ->
  (exists old,load 8 (dmem d) (W (U bp+8*U j))=Some old) ->
  genStIndex c ln bs mn ck i src fr=Some code ->
  Triple code (fun t=>t=d) (fun t=>WordStoreResult (fun r=>In r fr) d (W (U bp+8*U j)) value t).
Proof.
  intros Eval P Layout LnFree BsFree SrcFree Value Len Fit Bound Base Owned Code; destruct i.
  { cbn [AguaL.evalE] in Eval; inversion Eval; subst j; cbn [genStIndex] in Code.
    destruct (U w0 <? 2^28); [|discriminate]; destruct fr as [|temp rest]; [discriminate|].
    assert (Free : OperandFree (oneReg temp) src).
    { eapply operandFree_mono; [|exact SrcFree]. unfold oneReg; intros q Eq; subst q; now left. }
    destruct ((U w0 <? Z.of_nat mn)||negb ck).
    - inversion Code; subst code; eapply triple_weaken;
        [intros t Eq; exact Eq| |eapply base_word_store;
          [exact Base|apply store_offset_address|exact Value|exact Free|exact Owned]].
      intros t Store; eapply word_store_weaken; [|exact Store]. unfold oneReg; intros q Eq; subst q; now left.
    - inversion Code; subst code; eapply triple_weaken;
        [intros t Eq; exact Eq| |eapply guard_base_store with (guard:=[Instruction (Cmp (Mem ln) (Imm (U w0)));jcc CBE "ca_error"%string]);
          [eapply constant_check_correct; [exact Len|split; [apply U_range|exact Bound]|exact (proj2 Fit)]|
           exact Base|apply store_offset_address|exact Value|exact Free|exact Owned]].
      intros t Store; eapply word_store_weaken; [|exact Store]. unfold oneReg; intros q Eq; subst q; now left. }
  all: eapply dynamicSt_correct;
    [exact Eval|exact P|exact Layout|exact LnFree|exact BsFree|exact SrcFree|exact Value|exact Len|exact Fit|exact Bound|exact Base|exact Owned|exact Code].
Qed.
Print Assumptions genSt_factor.
Print Assumptions genStIndex_correct.
End AguaLGenStoreIndex.
