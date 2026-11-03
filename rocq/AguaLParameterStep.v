(** Exact register-parameter initialization. Allocated parameters stay in
    their incoming ABI register; other parameters are stored to frame slots. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Hoare X64Frames X64RegFrame X64FullFrame
  AguaL AguaLOperands AguaLCompileExpr AguaLCompileContext AguaLWordStorePrimitive AguaLLocalTarget
  AguaLLocalUpdate AguaLAssignmentCommand AguaLLocalState AguaLAllocationFacts AguaLFunctionEntry AguaLZeroEntryStep.
Import ListNotations X64Words X64 X64Hoare X64Frames X64RegFrame X64FullFrame AguaLOperands AguaLCompileExpr AguaLCompileContext
  AguaLWordStorePrimitive AguaLLocalTarget AguaLLocalUpdate AguaLAssignmentCommand AguaLLocalState AguaLAllocationFacts AguaLFunctionEntry AguaLZeroEntryStep.
Set Implicit Arguments.
Module AguaLParameterStep.
Definition storeParam c i r := match lookupAlloc i (allocation c) with Some _=>[]|None=>[movMR (localSlot i) r] end.
Record ParamStoreResult c i d v t : Prop := {
  param_frame : FullFrame (fun _=>False) (localRegion c i d) d t;
  param_value : localValue c i t v
}.
Lemma param_as_local c i d v t : ParamStoreResult c i d v t -> LocalStoreResult c i d v t.
Proof. intros [F V]; constructor; [eapply full_weaken with (A:=fun _=>False); [intros r H; contradiction|intros q H; exact H|exact F]|exact V]. Qed.
Theorem storeParam_correct c i r d : (forall q,lookupAlloc i (allocation c)=Some q -> q=r) -> localOwned c i d ->
  Triple (storeParam c i r) (fun t=>t=d) (fun t=>ParamStoreResult c i d (regs d r) t).
Proof.
  intros Alloc Owned; unfold storeParam; destruct (lookupAlloc i (allocation c)) as [q|] eqn:E.
  - eapply triple_weaken with (Q:=fun t=>t=d); [intros t H; exact H| |apply triple_nil].
    intros t ->; constructor; [apply full_refl|]. unfold localValue,localRM; rewrite E,(Alloc q eq_refl); reflexivity.
  - eapply triple_weaken; [intros t H; exact H| |eapply direct_word_store with (value:=regs d r);
      [reflexivity|reflexivity|unfold localOwned in Owned; rewrite E in Owned; exact Owned]].
    intros t V; constructor; [unfold localRegion; rewrite E; exact (word_store_frame V)|].
    exact (local_store_value (@local_memory_result c i d (regs d r) t E V)).
Qed.
Theorem storeParam_locals c i r l d : AllocationGood c -> LocalsAt c l d ->
  (i<localsCount c)%nat -> (8*Z.of_nat (localsCount c)<=wordModulus)%Z ->
  (forall q,lookupAlloc i (allocation c)=Some q -> q=r) ->
  Triple (storeParam c i r) (fun t=>t=d)
    (fun t=>ParamStoreResult c i d (regs d r) t /\ LocalsAt c (AguaL.setLoc l i (regs d r)) t).
Proof.
  intros Good Locals Bound Fit Alloc; eapply triple_weaken; [intros t E; exact E| |apply storeParam_correct; [exact Alloc|]].
  - intros t V; split; [exact V|]. eapply locals_after_assignment with (e:=AguaL.Const (W 0));
      [exact Good|exact Locals|exact Bound| |apply local_store_update; apply param_as_local; exact V].
    cbn [AguaLTemps.AguaLTemps.tempsE]; rewrite Nat.add_0_r; exact Fit.
  - unfold localOwned; destruct (lookupAlloc i (allocation c)) as [q|] eqn:E; [exact I|].
    specialize (Locals i Bound); unfold localValue,localRM in Locals; rewrite E in Locals.
    cbn [operandValue] in Locals; destruct (load 8 (dmem d) (addr d (localSlot i))) eqn:L; [eauto|discriminate].
Qed.
Print Assumptions storeParam_locals.
End AguaLParameterStep.
