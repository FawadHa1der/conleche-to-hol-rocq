(** The register-allocated packed-32 and fixed-half read generators. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse X64Hoare X64RegFrame AguaL
  AguaLOperands AguaLLeafObservation AguaLCompileExpr AguaLCompilerRead AguaLExprFacts AguaLExprBinary
  AguaLGen AguaLGenObserve AguaLGenLea AguaLGenAlu AguaLGenContract AguaLGenReadBlocks AguaLGenLoad.
Import ListNotations X64Words X64 X64Parse X64Hoare X64RegFrame
  AguaLOperands AguaLLeafObservation AguaLCompileExpr AguaLCompilerRead AguaLExprFacts AguaLExprBinary
  AguaLGen AguaLGenObserve AguaLGenLea AguaLGenAlu AguaLGenContract AguaLGenReadBlocks AguaLGenLoad.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLGenNarrow.
Definition narrowGen ctx kind ln bs ck i (gi : GenF) dst fr := match fr with
  | temp::_=>match regOf ctx i with
    | Some r=>Some (indexedCode ck kind r temp dst ln bs)
    | None=>option_map (fun ci=>ci++indexedCode ck kind dst temp dst ln bs) (gi dst fr) end
  | []=>None end.
Lemma narrow_packed ctx ln bs ck i gi dst fr :
  genLd32 ctx ln bs ck i gi dst fr=narrowGen ctx Read32 ln bs ck i gi dst fr.
Proof. destruct fr; [reflexivity|]; destruct (regOf ctx i); reflexivity. Qed.
Lemma narrow_half ctx ln bs high ck i gi dst fr :
  genLd32h ctx ln bs high ck i gi dst fr=narrowGen ctx (ReadHalf high) ln bs ck i gi dst fr.
Proof. destruct fr; [reflexivity|]; destruct (regOf ctx i); reflexivity. Qed.
Theorem narrowGen_correct c w l e i kind ln bs ck : Correct c w l i ->
  forall dst fr d j n bp value code,
  AguaL.evalE i l=AguaL.Ok j -> Pre c w l d e dst fr ->
  Facts (core c) w l d i -> RegSafe (core c) i (allowed dst fr) ->
  AddressFree (allowed dst fr) ln -> AddressFree (allowed dst fr) bs ->
  load 8 (dmem d) (addr d ln)=Some n -> 0<=n<wordModulus -> U j<n ->
  load 8 (dmem d) (addr d bs)=Some (U bp) ->
  load (readWidth kind) (dmem d) (readAddress kind bp j)=Some (U value) ->
  narrowGen (core c) kind ln bs ck i (gen c i) dst fr=Some code ->
  Triple code (fun t=>t=d) (fun t=>RegValue (allowed dst fr) d t dst value).
Proof.
  intros IH dst fr d j n bp value code EI P FI SI LnFree BsFree Len Fit Bound Base Data Code.
  unfold narrowGen in Code; destruct fr as [|temp rest]; [discriminate|].
  destruct (regOf (core c) i) as [r|] eqn:Reg.
  - inversion Code; subst code.
    assert (Index : regs d r=j) by (eapply regOf_ready; [exact Reg|eapply facts_simple; [exact FI|eapply regOf_simple; exact Reg|exact EI]]).
    pose proof (@regOf_free (core c) i r (allowed dst (temp::rest)) Reg SI) as Free.
    assert (Different : r<>temp) by (intro E; apply Free; subst r; unfold allowed; right; now left).
    eapply triple_weaken; [intros t E; exact E| |eapply indexedCode_correct;
      [exact Different|exact Len|exact Fit|rewrite Index; exact Bound|exact Base|rewrite Index; exact Data]].
    intros t V; eapply rv_weaken; [|exact V]. unfold allowed; cbn [In]; tauto.
  - destruct (gen c i dst (temp::rest)) as [ci|] eqn:GI; [|discriminate].
    cbn [option_map] in Code; inversion Code; subst code.
    pose proof (IH dst (temp::rest) d j ci GI EI (pre_initial_child i P FI SI)) as Index.
    eapply triple_bind; [exact Index|]; intros di V.
    pose proof (pre_distinct P) as ND; inversion ND as [|? ? NotDst NDrest]; subst.
    assert (Different : dst<>temp) by (intro E; apply NotDst; left; symmetry; exact E).
    eapply triple_weaken; [intros t E; exact E| |eapply indexedCode_correct;
      [exact Different| |exact Fit|rewrite (rv_value V); exact Bound| |]].
    + intros out R; constructor.
      * eapply frame_continue; [exact (rv_frame V)|exact (rv_frame R)|]. unfold allowed; cbn [In]; tauto.
      * exact (rv_value R).
    + rewrite (rf_memory (rv_frame V)),(addr_regFrame (rv_frame V) LnFree); exact Len.
    + rewrite (rf_memory (rv_frame V)),(addr_regFrame (rv_frame V) BsFree); exact Base.
    + rewrite (rf_memory (rv_frame V)),(rv_value V); exact Data.
Qed.
Theorem genLd32_correct c w l e i ln bs ck : Correct c w l i ->
  forall dst fr d j n bp value code,
  AguaL.evalE i l=AguaL.Ok j -> Pre c w l d e dst fr ->
  Facts (core c) w l d i -> RegSafe (core c) i (allowed dst fr) ->
  AddressFree (allowed dst fr) ln -> AddressFree (allowed dst fr) bs ->
  load 8 (dmem d) (addr d ln)=Some n -> 0<=n<wordModulus -> U j<n ->
  load 8 (dmem d) (addr d bs)=Some (U bp) ->
  load 4 (dmem d) (readAddress Read32 bp j)=Some (U value) ->
  genLd32 (core c) ln bs ck i (gen c i) dst fr=Some code ->
  Triple code (fun t=>t=d) (fun t=>RegValue (allowed dst fr) d t dst value).
Proof. intros IH dst fr d j n bp value code; rewrite narrow_packed; apply (@narrowGen_correct c w l e i Read32 ln bs ck IH). Qed.
Theorem genLd32h_correct c w l e i ln bs high ck : Correct c w l i ->
  forall dst fr d j n bp value code,
  AguaL.evalE i l=AguaL.Ok j -> Pre c w l d e dst fr ->
  Facts (core c) w l d i -> RegSafe (core c) i (allowed dst fr) ->
  AddressFree (allowed dst fr) ln -> AddressFree (allowed dst fr) bs ->
  load 8 (dmem d) (addr d ln)=Some n -> 0<=n<wordModulus -> U j<n ->
  load 8 (dmem d) (addr d bs)=Some (U bp) ->
  load 4 (dmem d) (readAddress (ReadHalf high) bp j)=Some (U value) ->
  genLd32h (core c) ln bs high ck i (gen c i) dst fr=Some code ->
  Triple code (fun t=>t=d) (fun t=>RegValue (allowed dst fr) d t dst value).
Proof. intros IH dst fr d j n bp value code; rewrite narrow_half; apply (@narrowGen_correct c w l e i (ReadHalf high) ln bs ck IH). Qed.
Print Assumptions genLd32h_correct.
End AguaLGenNarrow.
