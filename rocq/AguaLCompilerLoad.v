(** Checked-array load suffix of the actual compileE rule for ld64.
    The index expression has already placed its value in RAX. The four actual
    instructions read the length descriptor, check the unsigned bound, read
    the base descriptor and perform the indexed little-endian 64-bit load. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Proofs X64Layout AguaL AguaLCompilerLeaf.
Import ListNotations X64Words X64 X64Parse X64Proofs X64Layout AguaLCompilerLeaf.
Open Scope string_scope.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLCompilerLoad.
Definition load64Code lenOff baseOff : list directive := [
  Instruction (Cmp (Reg RAX) (RM (Mem (slot R15 lenOff))));
  Instruction (JumpIf CAE "ca_error");
  Instruction (Mov64 (Reg RCX) (RM (Mem (slot R15 baseOff))));
  Instruction (Mov64 (Reg RAX) (RM (Mem (Addr RCX (Some (RAX,Sc8)) 0))))].
Definition lengthCompared d n := setFlags d
  (subFlags (regs d RAX) (W n) (sub (regs d RAX) (W n))).
Definition loaded64 d n baseWord value := setReg (setReg (lengthCompared d n) RCX baseWord) RAX value.
Record Array64 (d : data) (xs : list word) (lenOff baseOff : Z) (baseWord : word) : Prop := {
  array_length_fits : Z.of_nat (List.length xs) < wordModulus;
  array_length_descriptor : load 8 (dmem d) (addr d (slot R15 lenOff)) = Some (Z.of_nat (List.length xs));
  array_base_descriptor : load 8 (dmem d) (addr d (slot R15 baseOff)) = Some (U baseWord);
  array_elements : forall i v, AguaL.getZ xs i = Some v ->
    load 8 (dmem d) (W (U baseWord+8*i)) = Some (U v)
}.
Lemma getZ_bound A (xs : list A) i v : AguaL.getZ xs i = Some v ->
  0 <= i < Z.of_nat (List.length xs).
Proof.
  revert i; induction xs as [|a xs IH]; intros i H; [discriminate|].
  cbn [AguaL.getZ] in H. destruct (i =? 0) eqn:E.
  - apply Z.eqb_eq in E; subst. cbn [List.length]. rewrite Nat2Z.inj_succ; lia.
  - destruct (0 <? i) eqn:P; [|discriminate].
    specialize (IH _ H). cbn [List.length]. rewrite Nat2Z.inj_succ; lia.
Qed.
Lemma ev_cmpRM e Q s n r a v : fetch e (pc s) = Some (Cmp (Reg r) (RM (Mem a)),n) ->
  load 8 (dmem (machine s)) (addr (machine s) a) = Some v ->
  Eventually e Q (State (setFlags (machine s)
    (subFlags (regs (machine s) r) (W v) (sub (regs (machine s) r) (W v)))) n) ->
  Eventually e Q s.
Proof.
  intros H M K; eapply ev_instruction; [exact H|].
  cbn [interp]. rewrite readReg64. cbn [readOp readRM].
  apply readMem_wp; exists v; split; assumption.
Qed.
Lemma length_check_in_bounds d n : 0 <= n < wordModulus -> U (regs d RAX) < n ->
  test CAE (status (lengthCompared d n)) = false.
Proof.
  intros N I. unfold lengthCompared; cbn [status setFlags].
  rewrite cmp_unsigned_above_equal,U_W,Z.mod_small by exact N.
  apply Bool.negb_false_iff,Z.ltb_lt; exact I.
Qed.
Lemma length_check_oob d n : 0 <= n < wordModulus -> n <= U (regs d RAX) ->
  test CAE (status (lengthCompared d n)) = true.
Proof.
  intros N I. unfold lengthCompared; cbn [status setFlags].
  rewrite cmp_unsigned_above_equal,U_W,Z.mod_small by exact N.
  apply Bool.negb_true_iff,Z.ltb_ge; exact I.
Qed.
Lemma descriptor_after_compare d n off :
  addr (lengthCompared d n) (slot R15 off) = addr d (slot R15 off).
Proof. reflexivity. Qed.
Lemma indexed_after_base d n b :
  addr (setReg (lengthCompared d n) RCX b) (Addr RCX (Some (RAX,Sc8)) 0) =
  W (U b+8*U (regs d RAX)).
Proof.
  unfold addr; cbn [base index displacement regs setReg setFlags lengthCompared scaleZ].
  rewrite putReg_same,putReg_other by discriminate. now rewrite Z.add_0_r.
Qed.

Theorem load64Code_correct p (h : Host p) k d xs lenOff baseOff b value Q :
  Segment p k (load64Code lenOff baseOff) -> Array64 d xs lenOff baseOff b ->
  AguaL.getZ xs (U (regs d RAX)) = Some value ->
  Eventually (hostExecutable h) Q (State (loaded64 d (Z.of_nat (List.length xs)) b value)
    (addrOf h (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S k)))))) ->
  Eventually (hostExecutable h) Q (State d (addrOf h k)).
Proof.
  intros C R V K. destruct R as [N L B E].
  pose proof (@getZ_bound word xs _ _ V) as I.
  unfold load64Code in C. pose proof (segment_tail C) as C1.
  pose proof (segment_tail C1) as C2. pose proof (segment_tail C2) as C3.
  eapply ev_cmpRM; [eapply segment_instruction; exact C|exact L|].
  change (Eventually (hostExecutable h) Q (State (lengthCompared d (Z.of_nat (List.length xs)))
    (addrOf h (Datatypes.S k)))).
  eapply ev_branch; [eapply segment_instruction; exact C1|].
  cbn [machine]. rewrite length_check_in_bounds by lia.
  eapply ev_movRM; [eapply segment_instruction; exact C2|exact B|].
  rewrite W_U.
  eapply ev_movRM; [eapply segment_instruction; exact C3| |].
  - cbn [machine]. rewrite indexed_after_base. exact (E _ _ V).
  - rewrite W_U. exact K.
Qed.
Theorem load64Code_out_of_bounds p (h : Host p) k d lenOff baseOff n Q :
  Segment p k (load64Code lenOff baseOff) ->
  load 8 (dmem d) (addr d (slot R15 lenOff)) = Some n ->
  0 <= n < wordModulus -> n <= U (regs d RAX) ->
  Eventually (hostExecutable h) Q (State (lengthCompared d n) (labels (hostExecutable h) "ca_error")) ->
  Eventually (hostExecutable h) Q (State d (addrOf h k)).
Proof.
  intros C L N I K. unfold load64Code in C.
  eapply ev_cmpRM; [eapply segment_instruction; exact C|exact L|].
  change (Eventually (hostExecutable h) Q (State (lengthCompared d n) (addrOf h (Datatypes.S k)))).
  eapply ev_branch; [eapply segment_instruction; exact (segment_tail C)|].
  cbn [machine]. rewrite length_check_oob by assumption; exact K.
Qed.
Print Assumptions load64Code_correct.
End AguaLCompilerLoad.
