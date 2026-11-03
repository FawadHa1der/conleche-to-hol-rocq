(** Actual fallback st64 suffix from ConAgua.Compiler.compileS. RAX holds
    the evaluated index and RDX the value. The memory result is the real
    eight-byte store; its word round trip is derived, not assumed. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Proofs X64Layout X64Memory
  AguaL AguaLCompilerLeaf AguaLCompilerLoad.
Import ListNotations X64Words X64 X64Parse X64Proofs X64Layout X64Memory
  AguaLCompilerLeaf AguaLCompilerLoad.
Open Scope string_scope.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLCompilerStore.
Definition store64Code lenOff baseOff : list directive := [
  Instruction (Cmp (Reg RAX) (RM (Mem (slot R15 lenOff))));
  Instruction (JumpIf CAE "ca_error");
  Instruction (Mov64 (Reg RCX) (RM (Mem (slot R15 baseOff))));
  Instruction (Mov64 (Mem (Addr RCX (Some (RAX,Sc8)) 0)) (RM (Reg RDX)))].
Definition stored64 d n baseWord :=
  setMem (setReg (lengthCompared d n) RCX baseWord)
    (store 8 (dmem d) (W (U baseWord+8*U (regs d RAX))) (U (regs d RDX))).
Theorem store64Code_correct p (h : Host p) k d xs lenOff baseOff b old Q :
  Segment p k (store64Code lenOff baseOff) -> Array64 d xs lenOff baseOff b ->
  AguaL.getZ xs (U (regs d RAX)) = Some old ->
  Eventually (hostExecutable h) Q (State (stored64 d (Z.of_nat (List.length xs)) b)
    (addrOf h (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S k)))))) ->
  Eventually (hostExecutable h) Q (State d (addrOf h k)).
Proof.
  intros C R V K. destruct R as [N L B E].
  pose proof (@getZ_bound word xs _ _ V) as I.
  unfold store64Code in C. pose proof (segment_tail C) as C1.
  pose proof (segment_tail C1) as C2. pose proof (segment_tail C2) as C3.
  eapply ev_cmpRM; [eapply segment_instruction; exact C|exact L|].
  change (Eventually (hostExecutable h) Q (State (lengthCompared d (Z.of_nat (List.length xs)))
    (addrOf h (Datatypes.S k)))).
  eapply ev_branch; [eapply segment_instruction; exact C1|].
  cbn [machine]. rewrite length_check_in_bounds by lia.
  eapply ev_movRM; [eapply segment_instruction; exact C2|exact B|]. rewrite W_U.
  eapply ev_movMR; [eapply segment_instruction; exact C3| |].
  - cbn [machine]. rewrite indexed_after_base. exact (E _ _ V).
  - cbn [machine]. rewrite indexed_after_base. exact K.
Qed.
Theorem stored64_read_back d n b :
  load 8 (dmem (stored64 d n b)) (W (U b+8*U (regs d RAX))) = Some (U (regs d RDX)).
Proof. apply load_store_word. Qed.
Theorem store64Code_out_of_bounds p (h : Host p) k d lenOff baseOff n Q :
  Segment p k (store64Code lenOff baseOff) ->
  load 8 (dmem d) (addr d (slot R15 lenOff)) = Some n ->
  0 <= n < wordModulus -> n <= U (regs d RAX) ->
  Eventually (hostExecutable h) Q (State (lengthCompared d n) (labels (hostExecutable h) "ca_error")) ->
  Eventually (hostExecutable h) Q (State d (addrOf h k)).
Proof.
  intros C L N I K. unfold store64Code in C.
  eapply ev_cmpRM; [eapply segment_instruction; exact C|exact L|].
  change (Eventually (hostExecutable h) Q (State (lengthCompared d n) (addrOf h (Datatypes.S k)))).
  eapply ev_branch; [eapply segment_instruction; exact (segment_tail C)|].
  cbn [machine]. rewrite length_check_oob by assumption; exact K.
Qed.
Print Assumptions store64Code_correct.
End AguaLCompilerStore.
