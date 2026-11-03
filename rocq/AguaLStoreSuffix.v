(** The actual checked byte/word/packed32 store suffixes. The result records
    the concrete memory update and register frame; an out-of-range index
    follows the real conditional jump to ca_error before any store. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Proofs X64Layout X64Memory X64Hoare
  X64Frames X64RegFrame X64FullFrame X64ExitHoare X64ByteStore X64StoreValues
  AguaL AguaLCompilerLeaf AguaLCompileExpr AguaLGen AguaLGenObserve AguaLGenContract
  AguaLGenReadPrimitive AguaLGenGuardErrors AguaLCompileStmt.
Import ListNotations X64Words X64 X64Parse X64Proofs X64Layout X64Memory X64Hoare
  X64Frames X64RegFrame X64FullFrame X64ExitHoare X64ByteStore X64StoreValues
  AguaLCompilerLeaf AguaLCompileExpr AguaLGen AguaLGenObserve AguaLGenContract
  AguaLGenReadPrimitive AguaLGenGuardErrors AguaLCompileStmt.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLStoreSuffix.
Inductive kind := ByteStore | WordStore | PackedStore.
Definition width k := match k with ByteStore=>1%nat|WordStore=>8%nat|PackedStore=>4%nat end.
Definition scaleOf k := match k with ByteStore=>Sc1|WordStore=>Sc8|PackedStore=>Sc4 end.
Definition targetAddress k := Addr RCX (Some (RAX,scaleOf k)) 0.
Definition targetWord k bp i := W (U bp+scaleZ (scaleOf k)*U i).
Definition storeInstruction k := match k with
  | ByteStore=>Instruction (Mov8 (targetAddress k) RDX)
  | WordStore=>movMR (targetAddress k) RDX
  | PackedStore=>Instruction (Mov32 (Mem (targetAddress k)) (Reg RDX)) end.
Definition checkedStore k ln bs := chkR RAX ln++[movRM RCX bs;storeInstruction k].
Lemma target_after_base k d bp : addr (setReg d RCX bp) (targetAddress k)=targetWord k bp (regs d RAX).
Proof.
  unfold addr,targetAddress,targetWord; cbn [base index displacement regs setReg];
  rewrite putReg_same,putReg_other by discriminate; rewrite Z.add_0_r; reflexivity.
Qed.
Lemma storeInstruction_exact k d : (exists old,load (width k) (dmem d) (addr d (targetAddress k))=Some old) ->
  Triple [storeInstruction k] (fun t=>t=d) (fun t=>t=storedValue (width k) d (targetAddress k) (regs d RDX)).
Proof. destruct k; [apply mov8_exact|apply word_store_exact; reflexivity|apply dword_store_exact]. Qed.
Record StoreOutcome k bp before after : Prop := {
  stored_frame : FullFrame (oneReg RCX) (region (targetWord k bp (regs before RAX)) (width k)) before after;
  stored_contents : dmem after=store (width k) (dmem before) (targetWord k bp (regs before RAX)) (U (regs before RDX));
  stored_base : regs after RCX=bp
}.
Theorem checkedStore_correct k ln bs d n bp old :
  load 8 (dmem d) (addr d ln)=Some n -> 0<=n<wordModulus -> U (regs d RAX)<n ->
  load 8 (dmem d) (addr d bs)=Some (U bp) ->
  load (width k) (dmem d) (targetWord k bp (regs d RAX))=Some old ->
  Triple (checkedStore k ln bs) (fun t=>t=d) (fun t=>StoreOutcome k bp d t).
Proof.
  intros Len Fit Bound Base Owned; unfold checkedStore; eapply triple_bind.
  - exact (@checkReg_correct true RAX ln d n Len Fit Bound).
  - intros cmp F; assert (Base' : load 8 (dmem cmp) (addr cmp bs)=Some (U bp)).
    { rewrite (rf_memory F),(addr_noRegs bs F); exact Base. }
    change (Triple ([movRM RCX bs]++[storeInstruction k]) (fun t=>t=cmp) (fun t=>StoreOutcome k bp d t)).
    eapply triple_bind with (Q:=fun t=>t=setReg cmp RCX bp).
    + eapply triple_weaken with (P:=fun t=>load 8 (dmem t) (addr t bs)=Some (U bp) /\ setReg t RCX (W (U bp))=setReg cmp RCX bp)
        (Q:=fun t=>t=setReg cmp RCX bp).
      * intros t Eq; subst t; split; [exact Base'|rewrite W_U; reflexivity].
      * intros t Eq; exact Eq.
      * exact (@triple_movRM RCX bs (U bp) (fun t=>t=setReg cmp RCX bp)).
    + intros loaded Eq; subst loaded.
      assert (AXEq : regs cmp RAX=regs d RAX) by (apply (rf_regs F); unfold noRegs; tauto).
      assert (DXEq : regs cmp RDX=regs d RDX) by (apply (rf_regs F); unfold noRegs; tauto).
      assert (Addr : addr (setReg cmp RCX bp) (targetAddress k)=targetWord k bp (regs d RAX)) by (rewrite target_after_base,AXEq; reflexivity).
      eapply triple_weaken with (Q:=fun t=>t=storedValue (width k) (setReg cmp RCX bp) (targetAddress k) (regs (setReg cmp RCX bp) RDX));
        [intros t Eq; exact Eq| |apply storeInstruction_exact].
      * intros t Eq; subst t; constructor.
        -- eapply full_trans_same.
           ++ apply full_from_register; eapply rf_weaken; [|eapply rf_trans; [exact F|apply rf_reg]].
              unfold regUnion,noRegs; intros r [Impossible|R]; [contradiction|exact R].
           ++ eapply full_weaken with (A:=fun _=>False) (B:=region (addr (setReg cmp RCX bp) (targetAddress k)) (width k));
                [intros r Impossible; contradiction|rewrite Addr; auto|apply store_value_frame].
        -- unfold storedValue; cbn [dmem setMem setReg regs]; rewrite Addr,(rf_memory F),putReg_other,DXEq by discriminate; reflexivity.
        -- apply putReg_same.
      * exists old; cbn [dmem setReg]; rewrite Addr,(rf_memory F); exact Owned.
Qed.
Theorem checkedStore_error k ln bs d n : load 8 (dmem d) (addr d ln)=Some n ->
  0<=n<wordModulus -> n<=U (regs d RAX) -> Exits (checkedStore k ln bs) "ca_error"%string (fun t=>t=d).
Proof.
  intros Len Fit Bound; unfold checkedStore; apply exits_suffix; exact (@checkReg_exits RAX ln d n Len Fit Bound).
Qed.
Print Assumptions checkedStore_correct.
Print Assumptions checkedStore_error.
End AguaLStoreSuffix.
