(** Concrete local destinations chosen from the same finite allocation list
    as expression lowering: an allocated register or its stack word. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse X64Memory X64Hoare X64Frames X64RegFrame X64FullFrame X64StoreValues
  AguaLCompilerLeaf AguaLOperands AguaLCompileExpr AguaLCompileContext AguaLWordStorePrimitive.
Import ListNotations X64Words X64 X64Parse X64Memory X64Hoare X64Frames X64RegFrame X64FullFrame X64StoreValues
  AguaLCompilerLeaf AguaLOperands AguaLCompileExpr AguaLCompileContext AguaLWordStorePrimitive.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLLocalTarget.
Definition localSlot x := slot RSP (8*Z.of_nat x).
Definition localRM c x := match lookupAlloc x (allocation c) with Some r=>Reg r|None=>Mem (localSlot x) end.
Definition localValue c x d v := operandValue d (RM (localRM c x))=Some v.
Definition localRegisters c x := match lookupAlloc x (allocation c) with Some r=>oneReg r|None=>fun _=>False end.
Definition localRegion c x d := match lookupAlloc x (allocation c) with Some _=>fun _=>False|None=>region (addr d (localSlot x)) 8 end.
Definition localOwned c x d := match lookupAlloc x (allocation c) with Some _=>True|None=>exists old,load 8 (dmem d) (addr d (localSlot x))=Some old end.
Record LocalStoreResult c x d v t : Prop := {
  local_store_frame : FullFrame (localRegisters c x) (localRegion c x d) d t;
  local_store_value : localValue c x t v
}.
Lemma local_register_result c x r d v t : lookupAlloc x (allocation c)=Some r -> RegValue (oneReg r) d t r v -> LocalStoreResult c x d v t.
Proof.
  intros Alloc V; constructor.
  - unfold localRegisters,localRegion; rewrite Alloc; apply full_from_register; exact (rv_frame V).
  - unfold localValue,localRM; rewrite Alloc; cbn [operandValue]; rewrite (rv_value V); reflexivity.
Qed.
Lemma local_memory_result c x d v t : lookupAlloc x (allocation c)=None ->
  WordStoreResult (fun _=>False) d (addr d (localSlot x)) v t -> LocalStoreResult c x d v t.
Proof.
  intros Alloc Store; constructor.
  - unfold localRegisters,localRegion; rewrite Alloc; exact (word_store_frame Store).
  - unfold localValue,localRM; rewrite Alloc; cbn [operandValue].
    assert (Addr : addr t (localSlot x)=addr d (localSlot x)).
    { unfold localSlot,slot,addr; cbn [base index displacement]; rewrite (full_regs (word_store_frame Store) RSP ltac:(tauto)); reflexivity. }
    rewrite Addr,(word_store_memory Store),load_store_word; cbn [option_map]; rewrite W_U; reflexivity.
Qed.
Theorem storeRax_correct c x d v : regs d RAX=v -> localOwned c x d ->
  Triple [storeRax c x] (fun t=>t=d) (fun t=>LocalStoreResult c x d v t).
Proof.
  intros Value Owned; unfold storeRax,localOwned in *; destruct (lookupAlloc x (allocation c)) as [r|] eqn:Alloc.
  - eapply triple_weaken with (P:=fun t=>setReg t r (regs t RAX)=setReg d r v) (Q:=fun t=>t=setReg d r v).
    + intros t Eq; subst t; rewrite Value; reflexivity.
    + intros t Eq; subst t; apply local_register_result with (r:=r); [exact Alloc|apply rv_reg].
    + exact (@triple_movRR r RAX (fun t=>t=setReg d r v)).
  - eapply triple_weaken with (Q:=fun t=>WordStoreResult (fun _=>False) d (addr d (localSlot x)) v t).
    + intros t Eq; exact Eq.
    + intros t Store; apply local_memory_result; assumption.
    + eapply direct_word_store; [reflexivity|cbn [operandValue]; rewrite Value; reflexivity|exact Owned].
Qed.
Print Assumptions storeRax_correct.
End AguaLLocalTarget.
