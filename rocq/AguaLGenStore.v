(** Complete successful non-table-relative genSt refinement. The emitted
    value-first evaluation order is composed with the exact index selector. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Hoare X64RegFrame AguaL AguaLOperands AguaLCompileExpr
  AguaLHeapView AguaLTier AguaLExprFacts AguaLGen AguaLGenObserve AguaLGenContract
  AguaLCompileContext AguaLCompileStores AguaLGenStoreValue AguaLWordStorePrimitive AguaLGenStoreIndex.
Import ListNotations X64Words X64 X64Hoare X64RegFrame AguaLOperands AguaLCompileExpr
  AguaLHeapView AguaLTier AguaLExprFacts AguaLGen AguaLGenObserve AguaLGenContract
  AguaLCompileContext AguaLCompileStores AguaLGenStoreValue AguaLWordStorePrimitive AguaLGenStoreIndex.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLGenStore.
Lemma pool_pre_frame_sub c w l d t e fr rest : PoolPre c w l d e fr ->
  RegFrame (fun r=>In r fr) d t -> (forall r,In r rest -> In r fr) -> NoDup rest ->
  PoolPre c w l t e rest.
Proof.
  intros P F Sub ND; constructor.
  - exact ND.
  - intro H; apply (pool_table P),Sub,H.
  - intros x X H; apply (pool_tier P X),Sub,H.
  - eapply facts_regFrame; [exact F|exact (pool_table P)|exact (pool_registers P)|exact (pool_source P)].
  - eapply regSafe_mono; [exact Sub|exact (pool_registers P)].
  - intros x X; rewrite (rf_regs F RSI (pool_tier P X)); apply (pool_cache P),X.
  - eapply tableFacts_frame; [exact F|exact (pool_table P)|exact (pool_relative P)].
Qed.
Theorem genSt_correct c w l i e ln bs mn ck fr d j value n bp code :
  genSt c ln bs mn ck i e fr=Some code ->
  AguaL.evalE i l=AguaL.Ok j -> AguaL.evalE e l=AguaL.Ok value ->
  PoolPre c w l d i fr -> PoolPre c w l d e fr -> Layouts (exprContext c) i -> Layouts (exprContext c) e ->
  AddressFree (fun r=>In r fr) ln -> AddressFree (fun r=>In r fr) bs ->
  load 8 (dmem d) (addr d ln)=Some n -> 0<=n<wordModulus -> U j<n ->
  load 8 (dmem d) (addr d bs)=Some (U bp) ->
  (exists old,load 8 (dmem d) (W (U bp+8*U j))=Some old) ->
  Triple code (fun t=>t=d) (fun t=>WordStoreResult (fun r=>In r fr) d (W (U bp+8*U j)) value t).
Proof.
  intros Code EI EV PI PV LI LV LnFree BsFree Len Fit Bound Base Owned.
  rewrite genSt_factor in Code; destruct (genStV c e fr) as [[[cv src] rest]|] eqn:GV; [|discriminate].
  cbn [obind] in Code; destruct (genStIndex c ln bs mn ck i src rest) as [ci|] eqn:GI; [|discriminate].
  inversion Code; subst code; eapply triple_bind; [eapply genStV_correct; eauto|].
  intros mid V; eapply triple_weaken with (Q:=fun t=>WordStoreResult (fun r=>In r rest) mid (W (U bp+8*U j)) value t);
    [intros t Eq; exact Eq| |eapply genStIndex_correct;
      [exact EI| |exact LI| | |exact (stv_free V)|exact (stv_value V)| |exact Fit|exact Bound| | |exact GI]].
  - intros out Store; eapply word_store_weaken; [|eapply word_store_after_frame; [exact (stv_frame V)|exact Store]].
    intros q [Q|Q]; [exact Q|apply (stv_subset V),Q].
  - eapply pool_pre_frame_sub; [exact PI|exact (stv_frame V)|exact (stv_subset V)|exact (stv_distinct V)].
  - eapply addressFree_mono; [exact (stv_subset V)|exact LnFree].
  - eapply addressFree_mono; [exact (stv_subset V)|exact BsFree].
  - rewrite (rf_memory (stv_frame V)),(addr_regFrame (stv_frame V) LnFree); exact Len.
  - rewrite (rf_memory (stv_frame V)),(addr_regFrame (stv_frame V) BsFree); exact Base.
  - rewrite (rf_memory (stv_frame V)); exact Owned.
Qed.
Print Assumptions genSt_correct.
End AguaLGenStore.
