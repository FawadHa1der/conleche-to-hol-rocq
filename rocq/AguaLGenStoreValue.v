(** Exact optimized store-value lowering: immediate/register operands stay
    in place; generated values occupy one scratch register removed from the
    remaining pool. The source value and operand stability are proved. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool.
From ConLeche Require Import X64Words X64 X64Hoare X64RegFrame X64ExitHoare AguaL AguaLOperands AguaLLeafObservation
  AguaLTemps AguaLScalar AguaLCompileExpr AguaLHeapView AguaLTier AguaLExprFacts AguaLExprBinary
  AguaLGen AguaLGenObserve AguaLGenContract AguaLGenCorrect AguaLGenErrorContract AguaLGenErrors AguaLErrorFacts
  AguaLCompileContext AguaLCompileStores.
Import ListNotations X64Words X64 X64Hoare X64RegFrame X64ExitHoare AguaLOperands AguaLLeafObservation
  AguaLTemps AguaLScalar AguaLCompileExpr AguaLHeapView AguaLTier AguaLExprFacts AguaLExprBinary
  AguaLGen AguaLGenObserve AguaLGenContract AguaLGenCorrect AguaLGenErrorContract AguaLGenErrors AguaLErrorFacts
  AguaLCompileContext AguaLCompileStores.
Set Implicit Arguments.
Module AguaLGenStoreValue.
Record PoolPre c w l d e fr : Prop := {
  pool_distinct : NoDup fr;
  pool_table : ~In R15 fr;
  pool_tier : forall x,tierVariable c=Some x -> ~In RSI fr;
  pool_source : Facts (exprContext c) w l d e;
  pool_registers : RegSafe (exprContext c) e (fun r=>In r fr);
  pool_cache : CachedTier (exprContext c) l d;
  pool_relative : TableFacts (genContext c) w d
}.
Lemma pool_pre_cons c w l d e r rs : PoolPre c w l d e (r::rs) -> Pre (genContext c) w l d e r rs.
Proof. intros [ND Table Tier Source Regs Cache Rel]; constructor; assumption. Qed.
Lemma simple_free ctx e o A : simpleOp (leafContext ctx) e=Some o -> RegSafe ctx e A -> OperandFree A o.
Proof.
  intros O S; pose proof (@simpleOp_simple (leafContext ctx) e o O) as Simple.
  apply simpleOp_operand in O; destruct e; cbn [isSimple] in Simple; try discriminate; apply S,O.
Qed.
Record StoreValueResult fr rest src d value t : Prop := {
  stv_frame : RegFrame (fun r=>In r fr) d t;
  stv_value : operandValue t src=Some value;
  stv_free : OperandFree (fun r=>In r rest) src;
  stv_subset : forall r,In r rest -> In r fr;
  stv_distinct : NoDup rest
}.
Theorem genStV_correct c w l e fr code src rest d value :
  genStV c e fr=Some (code,src,rest) -> AguaL.evalE e l=AguaL.Ok value ->
  PoolPre c w l d e fr -> Layouts (exprContext c) e ->
  Triple code (fun t=>t=d) (fun t=>StoreValueResult fr rest src d value t).
Proof.
  intros Code Eval P Layout.
  assert (Direct : forall o,simpleOp (leafContext (exprContext c)) e=Some o ->
      Triple [] (fun t=>t=d) (fun t=>StoreValueResult fr fr o d value t)).
  { intros o Op; eapply triple_weaken with (P:=fun t=>t=d) (Q:=fun t=>t=d);
      [intros; assumption| |apply triple_nil].
    intros t Eq; subst t; constructor.
    - apply rf_refl.
    - eapply simpleOp_ready; [eapply facts_simple; [exact (pool_source P)|eapply simpleOp_simple,Op|exact Eval]|exact Op].
    - eapply simple_free; [exact Op|exact (pool_registers P)].
    - auto.
    - exact (pool_distinct P). }
  assert (Generated : forall r rs body,fr=r::rs -> gen (genContext c) e r rs=Some body ->
      Triple body (fun t=>t=d) (fun t=>StoreValueResult fr rs (RM (Reg r)) d value t)).
  { intros r rs body Eq Gen; subst fr.
    eapply triple_weaken; [intros t Eq; exact Eq| |exact (@gen_correct (genContext c) w l e Layout r rs d value body Gen Eval (pool_pre_cons P))].
    intros t V; pose proof (pool_distinct P) as ND; inversion ND as [|? ? NotR NDrs]; subst; constructor.
    - exact (rv_frame V).
    - cbn [operandValue]; rewrite (rv_value V); reflexivity.
    - exact NotR.
    - intros; right; assumption.
    - exact NDrs. }
  unfold genStV in Code; destruct (simpleOp (leafContext (exprContext c)) e) as [[[r|a]|z]|] eqn:Op; cbn in Code.
  - inversion Code; subst code src rest; apply Direct; reflexivity.
  - destruct fr as [|r rs]; [discriminate|]; destruct (gen (genContext c) e r rs) as [body|] eqn:Gen; [|discriminate].
    inversion Code; subst code src rest; eapply Generated; [reflexivity|exact Gen].
  - inversion Code; subst code src rest; apply Direct; reflexivity.
  - destruct fr as [|r rs]; [discriminate|]; destruct (gen (genContext c) e r rs) as [body|] eqn:Gen; [|discriminate].
    inversion Code; subst code src rest; eapply Generated; [reflexivity|exact Gen].
Qed.
Theorem genStV_error c w l e fr code src rest d err : genStV c e fr=Some (code,src,rest) ->
  AguaL.evalE e l=AguaL.Error err -> PoolPre c w l d e fr -> Layouts (exprContext c) e -> Analysis (genContext c) l ->
  Exits code "ca_error"%string (fun t=>t=d).
Proof.
  intros Code Eval P Layout Analysis; unfold genStV in Code.
  destruct (simpleOp (leafContext (exprContext c)) e) as [o|] eqn:Op.
  - exfalso; eapply simple_no_error; [eapply simpleOp_simple,Op|exact Eval].
  - destruct fr as [|r rs]; [discriminate|]; destruct (gen (genContext c) e r rs) as [body|] eqn:Gen; [|discriminate].
    inversion Code; subst code src rest; exact (@gen_error_correct (genContext c) w l e r rs d body err Gen Eval (pool_pre_cons P) Layout Analysis).
Qed.
Print Assumptions genStV_correct.
Print Assumptions genStV_error.
End AguaLGenStoreValue.
