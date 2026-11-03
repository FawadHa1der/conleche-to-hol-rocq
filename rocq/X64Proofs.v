(** Continuation rules over concrete x64 execution. These are the instruction
    rules required by the compiler simulation, not checker-phase axioms. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64.
Import ListNotations X64Words X64.
Open Scope Z_scope.
Set Implicit Arguments.
Module X64Proofs.

Lemma sub_carry_unsigned a b : cf (subFlags a b (sub a b)) = (U a <? U b).
Proof.
  change (negb (Z.eqb (U (sub a b)) (U a - U b)) = (U a <? U b)).
  rewrite sub_unsigned. destruct (U a <? U b) eqn:E.
  - apply Z.ltb_lt in E. apply Bool.negb_true_iff, Z.eqb_neq.
    pose proof (Z.mod_pos_bound (U a-U b) wordModulus ltac:(unfold wordModulus; lia)); lia.
  - apply Z.ltb_ge in E. rewrite Z.mod_small.
    + rewrite Z.eqb_refl; reflexivity.
    + pose proof (U_range a); pose proof (U_range b); lia.
Qed.
Lemma sub_zero_equal a b : zf (subFlags a b (sub a b)) = Z.eqb (U a) (U b).
Proof.
  change (Z.eqb (U (sub a b)) 0 = Z.eqb (U a) (U b)).
  rewrite sub_unsigned. destruct (Z.eqb (U a) (U b)) eqn:E.
  - apply Z.eqb_eq in E. rewrite E,Z.sub_diag. reflexivity.
  - apply Z.eqb_neq in E. apply Z.eqb_neq. intro H.
    apply Z.mod_divide in H; [|unfold wordModulus; lia].
    destruct H as [k H]. pose proof (U_range a); pose proof (U_range b).
    unfold wordModulus in *. nia.
Qed.
Lemma cmp_unsigned_below a b : test CB (subFlags a b (sub a b)) = (U a <? U b).
Proof. apply sub_carry_unsigned. Qed.
Lemma cmp_unsigned_above_equal a b : test CAE (subFlags a b (sub a b)) = negb (U a <? U b).
Proof. cbn [test]. now rewrite sub_carry_unsigned. Qed.
Lemma cmp_equal a b : test CE (subFlags a b (sub a b)) = eqb a b.
Proof. apply sub_zero_equal. Qed.
Lemma cmp_not_equal a b : test CNE (subFlags a b (sub a b)) = negb (eqb a b).
Proof. cbn [test]. now rewrite sub_zero_equal. Qed.

Lemma load_range n m a v : load n m a = Some v -> 0 <= v < 256 ^ Z.of_nat n.
Proof.
  revert a v. induction n as [|n IH]; intros a v H.
  - cbn in H; inversion H; cbn; lia.
  - cbn [load] in H. destruct (m a) as [b|]; [|discriminate].
    destruct (load n m (add a (W 1))) as [w|] eqn:E; [|discriminate].
    inversion H; subst. specialize (IH _ _ E). pose proof (UB_range b).
    change (0 <= UB b + 256*w < 256 ^ Z.of_nat (Datatypes.S n)).
    rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. nia.
Qed.
Lemma read_owned_range A n s a v (k : word -> data -> effect A) :
  load n (dmem s) a = Some v -> 0 <= v < 256 ^ Z.of_nat n.
Proof. apply load_range. Qed.
Lemma writeReg32_zero_extends A s r v (k : data -> effect A) :
  writeRM 4 s (Reg r) v k = k (setReg s r (W (U v mod 4294967296))).
Proof. reflexivity. Qed.
Lemma writeReg32_range s r v :
  U (regs (setReg s r (W (U v mod 4294967296))) r) < 4294967296.
Proof.
  cbn [regs setReg]. rewrite putReg_same,U_W.
  pose proof (Z.mod_pos_bound (U v) 4294967296 ltac:(lia)) as H.
  rewrite Z.mod_small by (unfold wordModulus; lia). lia.
Qed.
Lemma shiftCount_range s c : 0 <= shiftCount s c < 64.
Proof. destruct c; unfold shiftCount; apply Z.mod_pos_bound; lia. Qed.
Lemma shiftCount_masked_imm s z : shiftCount s (CImm z) = (z mod 256) mod 64.
Proof. unfold shiftCount. symmetry; apply Z.mod_mod_divide; exists 4; reflexivity. Qed.

Lemma ev_movRM e Q s n dst a v : fetch e (pc s) = Some (Mov64 (Reg dst) (RM (Mem a)),n) ->
  load 8 (dmem (machine s)) (addr (machine s) a) = Some v ->
  Eventually e Q (State (setReg (machine s) dst (W v)) n) -> Eventually e Q s.
Proof.
  intros H M K. eapply ev_instruction; [exact H|].
  cbn [interp readOp readRM]. apply readMem_wp. exists v; split; [exact M|].
  rewrite writeReg64; exact K.
Qed.
Lemma ev_movMR e Q s n a src old : fetch e (pc s) = Some (Mov64 (Mem a) (RM (Reg src)),n) ->
  load 8 (dmem (machine s)) (addr (machine s) a) = Some old ->
  Eventually e Q (State (setMem (machine s)
    (store 8 (dmem (machine s)) (addr (machine s) a) (U (regs (machine s) src)))) n) ->
  Eventually e Q s.
Proof.
  intros H M K. eapply ev_instruction; [exact H|].
  cbn [interp readOp]. rewrite readReg64. cbn [writeRM].
  apply writeMem_wp; split; [eauto|exact K].
Qed.
Lemma ev_lea e Q s n dst a : fetch e (pc s) = Some (Lea dst a,n) ->
  Eventually e Q (State (setReg (machine s) dst (addr (machine s) a)) n) -> Eventually e Q s.
Proof. intros H K; eapply ev_instruction; [exact H|exact K]. Qed.
Lemma ev_cmpRI e Q s n r z : fetch e (pc s) = Some (Cmp (Reg r) (Imm z),n) ->
  Eventually e Q (State (setFlags (machine s)
    (subFlags (regs (machine s) r) (W z) (sub (regs (machine s) r) (W z)))) n) ->
  Eventually e Q s.
Proof.
  intros H K; eapply ev_instruction; [exact H|].
  cbn [interp]. rewrite readReg64. exact K.
Qed.
Lemma ev_cmpRR e Q s n r t : fetch e (pc s) = Some (Cmp (Reg r) (RM (Reg t)),n) ->
  Eventually e Q (State (setFlags (machine s)
    (subFlags (regs (machine s) r) (regs (machine s) t)
      (sub (regs (machine s) r) (regs (machine s) t)))) n) -> Eventually e Q s.
Proof.
  intros H K; eapply ev_instruction; [exact H|].
  cbn [interp]. rewrite readReg64. cbn [readOp]. rewrite readReg64. exact K.
Qed.
Lemma ev_addRI e Q s n r z : fetch e (pc s) = Some (Bin Add (Reg r) (Imm z),n) ->
  let a := W z in let b := regs (machine s) r in let v := add a b in
  Eventually e Q (State (setReg (setFlags (machine s) (addFlags a b v)) r v) n) ->
  Eventually e Q s.
Proof.
  intros H; cbn zeta; intro K; eapply ev_instruction; [exact H|].
  cbn [interp readOp]. rewrite readReg64,writeReg64. exact K.
Qed.
Lemma ev_subRI e Q s n r z : fetch e (pc s) = Some (Bin Sub (Reg r) (Imm z),n) ->
  let a := W z in let b := regs (machine s) r in let v := sub b a in
  Eventually e Q (State (setReg (setFlags (machine s) (subFlags b a v)) r v) n) ->
  Eventually e Q s.
Proof.
  intros H; cbn zeta; intro K; eapply ev_instruction; [exact H|].
  cbn [interp readOp]. rewrite readReg64,writeReg64. exact K.
Qed.
Lemma ev_imulRI e Q s n r z : fetch e (pc s) = Some (IMul r (Imm z),n) ->
  let a := regs (machine s) r in let b := W z in let v := mul a b in
  let ov := negb (Z.eqb (S v) (S a * S b)) in
  (forall sf zf af pf, Eventually e Q
    (State (setFlags (setReg (machine s) r v) (Flags ov pf af zf sf ov)) n)) ->
  Eventually e Q s.
Proof.
  intros H; cbn zeta; intro K; eapply ev_instruction; [exact H|].
  cbn [interp]. rewrite readReg64. cbn [readOp undefinedProduct All]. exact K.
Qed.
Lemma ev_cmovRR e Q s n c dst src : fetch e (pc s) = Some (Cmov c dst (Reg src),n) ->
  Eventually e Q (State (setReg (machine s) dst
    (if test c (status (machine s)) then regs (machine s) src else regs (machine s) dst)) n) ->
  Eventually e Q s.
Proof.
  intros H K; eapply ev_instruction; [exact H|]. cbn [interp]. rewrite readReg64; exact K.
Qed.
Lemma ev_ret e Q s n v : fetch e (pc s) = Some (Ret,n) ->
  load 8 (dmem (machine s)) (regs (machine s) RSP) = Some v ->
  Eventually e Q (State (setReg (machine s) RSP (add (regs (machine s) RSP) (W 8))) (W v)) ->
  Eventually e Q s.
Proof.
  intros H M K; eapply ev_instruction; [exact H|]. cbn [interp].
  apply readMem_wp. exists v; split; assumption.
Qed.
Lemma ev_call e Q s n target old : fetch e (pc s) = Some (Call target,n) ->
  let sp := sub (regs (machine s) RSP) (W 8) in
  load 8 (dmem (machine s)) sp = Some old ->
  Eventually e Q (State (setMem (setReg (machine s) RSP sp)
    (store 8 (dmem (machine s)) sp (U n))) (labels e target)) -> Eventually e Q s.
Proof.
  intros H; cbn zeta; intros M K; eapply ev_instruction; [exact H|]. cbn [interp].
  apply writeMem_wp; split; [eauto|exact K].
Qed.

(** These two tests expose differences hidden by the former phase-call model:
    pop into RSP writes the popped word after the increment; an unowned source
    makes even a false conditional move invalid for the all-runs judgment. *)
Lemma pop_rsp_order A labels n s v (next : data -> effect A) jump :
  load 8 (dmem s) (regs s RSP) = Some v ->
  interp labels n (Pop (Reg RSP)) s next jump =
  ReadAccess (regs s RSP) 8 (next (setReg (setReg s RSP (add (regs s RSP) (W 8))) RSP (W v))).
Proof.
  intro H; unfold interp,readMem; rewrite H. now rewrite writeReg64.
Qed.
Lemma cmov_reads_false_source A labels n c r a s (next : data -> effect A) jump Q :
  load 8 (dmem s) (addr s a) = None ->
  ~ All Q (interp labels n (Cmov c r (Mem a)) s next jump).
Proof. intro H; unfold interp,readRM,readMem; rewrite H; cbn; tauto. Qed.
Print Assumptions ev_call.
Print Assumptions sub_carry_unsigned.
End X64Proofs.
