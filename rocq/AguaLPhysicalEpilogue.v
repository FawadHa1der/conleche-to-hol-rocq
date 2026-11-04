(** Actual epilogue arithmetic and RET produce the physical caller post.
    The return target is loaded from preserved concrete stack memory. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64RegFrame X64ReturnHoare
  AguaL AguaLCompileContext AguaLFunctionAllocation AguaLFunctionTrees AguaLCompileFunction AguaLFunctionEpilogue AguaLResultsContract
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalFrame AguaLProtectedMemory AguaLStatementPost
  AguaLPhysicalReturn AguaLPhysicalReturnPost AguaLPhysicalReturnAddress.
Import ListNotations X64Words X64 X64Memory X64RegFrame X64ReturnHoare
  AguaLCompileContext AguaLFunctionAllocation AguaLFunctionTrees AguaLCompileFunction AguaLFunctionEpilogue AguaLResultsContract
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalFrame AguaLProtectedMemory AguaLStatementPost
  AguaLPhysicalReturn AguaLPhysicalReturnPost AguaLPhysicalReturnAddress.
Set Implicit Arguments.
Module AguaLPhysicalEpilogue.
Definition physicalFunctionFrame fd := if frameless fd then 0%nat else functionFrame fd.
Lemma add_natural_address q n : add q (W (Z.of_nat n))=address (Z.to_nat (U q)+n).
Proof.
  rewrite <-(address_coordinate q) at 1; unfold add,address; rewrite !U_W,W_add_mod; rewrite Z.add_comm,W_add_mod,Z.add_comm,Nat2Z.inj_add; reflexivity.
Qed.
Lemma frame_top_address d F : add (regs d RSP) (W (8*Z.of_nat F))=address (frameTop d F).
Proof.
  replace (8*Z.of_nat F)%Z with (Z.of_nat (8*F)) by (rewrite Nat2Z.inj_mul; reflexivity).
  apply add_natural_address.
Qed.
Lemma results_stack_frame c vs d u : RegFrame (oneReg RSP) d u -> ResultOut c vs d -> ResultOut c vs u.
Proof.
  intros Frame [Count Values]; split; [exact Count|]; intros j J; specialize (Values j J).
  unfold ResultAt in *; destruct (j<?maxRes)%nat.
  - rewrite (rf_regs Frame (resReg j)); [exact Values|].
    intro E; exact (@result_not_control j RSP ltac:(cbn [In]; auto) (eq_sym E)).
  - unfold resultAddr,addr,AguaLCompilerLeaf.AguaLCompilerLeaf.slot; cbn [base index displacement].
    rewrite (rf_memory Frame),(rf_regs Frame R15 ltac:(unfold oneReg; discriminate)); exact Values.
Qed.
Theorem physical_epilogue G c fd l d target vs : LayoutOk G -> FrameBounds G d (physicalFunctionFrame fd) ->
  MemRel G (AguaL.heap l) (dmem d) -> ResultOut c vs d ->
  load 8 (dmem d) (address (frameTop d (physicalFunctionFrame fd)))=Some (U target) ->
  ReturnTriple (functionEpilogue fd) target (fun u=>u=d)
    (fun u=>MemRel G (AguaL.heap l) (dmem u) /\ TPost G (physicalFunctionFrame fd) d u /\ ResultOut c vs u).
Proof.
  intros L Bounds Memory Results Return.
  assert (SP:(if frameless fd then regs d RSP else add (regs d RSP) (W (8*Z.of_nat (functionFrame fd))))=
    address (frameTop d (physicalFunctionFrame fd))).
  { unfold physicalFunctionFrame; destruct (frameless fd).
    - unfold frameTop; rewrite Nat.mul_0_r,Nat.add_0_r,address_coordinate; reflexivity.
    - apply frame_top_address. }
  pose proof (@functionEpilogue_correct fd d (address (frameTop d (physicalFunctionFrame fd))) target SP Return) as Correct.
  eapply return_weaken; [intros u Eq; exact Eq| |exact Correct].
  intros u Out; pose proof (rv_frame Out) as Frame.
  split; [rewrite (rf_memory Frame); exact Memory|split].
  - constructor.
    + rewrite (rv_value Out).
      change (Z.to_nat (U (add (address (frameTop d (physicalFunctionFrame fd))) (W (Z.of_nat 8))))=frameTop d (physicalFunctionFrame fd)+8)%nat.
      rewrite add_natural_address.
      assert (TopBound:(Z.of_nat (frameTop d (physicalFunctionFrame fd))<wordModulus)%Z).
      { pose proof (@frame_return_bound G d (physicalFunctionFrame fd) 0 L Bounds ltac:(lia)); rewrite Nat.add_0_r in H; exact H. }
      rewrite (bounded_coordinate _ TopBound),bounded_coordinate; [reflexivity|eapply frame_return_bound; [exact L|exact Bounds|lia]].
    + apply (rf_regs Frame); unfold oneReg; discriminate.
    + apply (rf_regs Frame); unfold oneReg; discriminate.
    + rewrite (rf_regs Frame R14 ltac:(unfold oneReg; discriminate)); lia.
    + rewrite (rf_memory Frame); apply pres_refl.
  - eapply results_stack_frame; [exact Frame|exact Results].
Qed.
Print Assumptions physical_epilogue.
End AguaLPhysicalEpilogue.
