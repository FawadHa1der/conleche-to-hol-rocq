(** Indexed and constant-displacement read blocks of the optimized generator,
    composed from real guard/base-load/read instructions. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Hoare X64RegFrame
  AguaLCompilerLeaf AguaLCompileExpr AguaLCompilerRead AguaLGen AguaLGenObserve
  AguaLGenContract AguaLGenReadPrimitive.
Import ListNotations X64Words X64 X64Parse X64Hoare X64RegFrame
  AguaLCompilerLeaf AguaLCompileExpr AguaLCompilerRead AguaLGen AguaLGenObserve
  AguaLGenContract AguaLGenReadPrimitive.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLGenReadBlocks.
Definition indexedCode ck kind idx temp dst ln bs := checkReg ck idx ln++
  [movRM temp bs;readAny kind dst (Addr temp (Some (idx,readScale kind)) (readDisp kind))].
Lemma indexed_set_address kind d idx temp bp : idx<>temp ->
  addr (setReg d temp bp) (Addr temp (Some (idx,readScale kind)) (readDisp kind))=
    readAddress kind bp (regs d idx).
Proof.
  intro Ne; unfold addr,readAddress; cbn [base index displacement regs setReg].
  rewrite putReg_same,putReg_other by exact Ne; apply (f_equal W); ring.
Qed.
Theorem indexedCode_correct ck kind idx temp dst ln bs d n bp value :
  idx<>temp -> load 8 (dmem d) (addr d ln)=Some n -> 0<=n<wordModulus -> U (regs d idx)<n ->
  load 8 (dmem d) (addr d bs)=Some (U bp) ->
  load (readWidth kind) (dmem d) (readAddress kind bp (regs d idx))=Some (U value) ->
  Triple (indexedCode ck kind idx temp dst ln bs) (fun t=>t=d)
    (fun t=>RegValue (allowed dst [temp]) d t dst value).
Proof.
  intros Ne Len Fit Bound Base Data; unfold indexedCode.
  eapply triple_bind; [eapply checkReg_correct; [exact Len|exact Fit|exact Bound]|].
  intros dg F; eapply triple_weaken; [intros t E; exact E| |eapply readFromBase_correct with (bp:=bp)].
  - intros out V; constructor; [eapply frame_continue; [|exact (rv_frame V)|auto]|exact (rv_value V)].
    eapply rf_weaken; [|exact F]; unfold noRegs; tauto.
  - rewrite (rf_memory F),(addr_noRegs _ F); exact Base.
  - rewrite indexed_set_address by exact Ne; rewrite (rf_memory F),(rf_regs F idx ltac:(unfold noRegs; tauto)); exact Data.
Qed.
Definition offsetCode kind dst bs delta := [movRM dst bs;readAny kind dst (slot dst delta)].
Lemma slot_set_address d r bp delta : addr (setReg d r bp) (slot r delta)=W (U bp+delta).
Proof. unfold addr,slot; cbn [base index displacement regs setReg]; rewrite putReg_same,Z.add_0_r; reflexivity. Qed.
Theorem offsetCode_correct kind dst bs delta d bp value :
  load 8 (dmem d) (addr d bs)=Some (U bp) ->
  load (readWidth kind) (dmem d) (W (U bp+delta))=Some (U value) ->
  Triple (offsetCode kind dst bs delta) (fun t=>t=d)
    (fun t=>RegValue (oneReg dst) d t dst value).
Proof.
  intros Base Data; unfold offsetCode.
  eapply triple_weaken; [intros t E; exact E| |eapply readFromBase_correct with (bp:=bp);
    [exact Base|rewrite slot_set_address; exact Data]].
  intros t V; eapply rv_weaken; [|exact V]. unfold allowed,oneReg; cbn [In]; intuition congruence.
Qed.
Print Assumptions indexedCode_correct.
End AguaLGenReadBlocks.
