(** The actual binInstr/binCode lowering from ConAgua/Compiler/Compile.lean
    (lines 855-869 at the locked revision), proved for all nine L.BinOp
    constructors. The result, byte-memory preservation, register frame and
    control-flow successor are proved against X64.interp/Eventually. This
    component does not stand in for the full expression/statement compiler. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Proofs X64Layout.
Import ListNotations X64Words X64 X64Parse X64Proofs X64Layout.
Open Scope Z_scope.
Set Implicit Arguments.
Module X64CompilerBin.
Inductive binop := BAdd | BSub | BMul | BAnd | BOr | BXor | BShl | BShr | BMulHi.
Definition evalBin (op : binop) (a b : word) :=
  match op with
  | BAdd => add a b | BSub => sub a b | BMul => mul a b
  | BAnd => W (Z.land (U a) (U b)) | BOr => W (Z.lor (U a) (U b))
  | BXor => W (Z.lxor (U a) (U b))
  | BShl => W (Z.shiftl (U a) (U b mod 64))
  | BShr => W (Z.shiftr (U a) (U b mod 64))
  | BMulHi => W ((U a * U b) / wordModulus)
  end.
Definition binInstr op := match op with
  | BAdd => Bin Add (Reg RAX) (RM (Reg RCX))
  | BSub => Bin Sub (Reg RAX) (RM (Reg RCX))
  | BMul => IMul RAX (RM (Reg RCX))
  | BAnd => Bin And (Reg RAX) (RM (Reg RCX))
  | BOr => Bin Or (Reg RAX) (RM (Reg RCX))
  | BXor => Bin Xor (Reg RAX) (RM (Reg RCX))
  | BShl => Shift Shl (Reg RAX) CLow
  | BShr => Shift Shr (Reg RAX) CLow
  | BMulHi => Mul (Reg RCX)
  end.
Definition binCode op : list directive := match op with
  | BMulHi => [Instruction (binInstr op);Instruction (Mov64 (Reg RAX) (RM (Reg RDX)))]
  | _ => [Instruction (binInstr op)] end.
Definition resultReg op := match op with BMulHi=>RDX | _=>RAX end.
Record Result (before after : data) (dest : reg) (value : word) : Prop := {
  result_value : regs after dest = value;
  result_frame : forall r, r <> RAX -> r <> RDX -> regs after r = regs before r;
  result_memory : dmem after = dmem before;
  result_zmms : zmms after = zmms before
}.
Lemma result_one s f v : Result s (setReg (setFlags s f) RAX v) RAX v.
Proof.
  constructor; cbn [regs dmem zmms setReg setFlags]; try reflexivity.
  intros; apply putReg_other; assumption.
Qed.
Lemma result_one_no_flags s v : Result s (setReg s RAX v) RAX v.
Proof.
  constructor; cbn [regs dmem zmms setReg]; try reflexivity.
  intros; apply putReg_other; assumption.
Qed.
Lemma result_one_flags_after s f v : Result s (setFlags (setReg s RAX v) f) RAX v.
Proof. apply result_one. Qed.
Lemma result_two s f lo hi : Result s (setFlags (setReg (setReg s RAX lo) RDX hi) f) RDX hi.
Proof.
  constructor; cbn [regs dmem zmms setReg setFlags]; try reflexivity.
  intros r A D; repeat rewrite putReg_other by assumption; reflexivity.
Qed.
Lemma result_move_hi s t v : Result s t RDX v ->
  Result s (setReg t RAX (regs t RDX)) RAX v.
Proof.
  intros [V F M Z]; constructor; cbn [regs dmem zmms setReg]; auto.
  intros; rewrite putReg_other by assumption; auto.
Qed.
Lemma add_comm a b : add a b = add b a.
Proof. unfold add; now rewrite Z.add_comm. Qed.
Lemma mulhi_shift a b : W (Z.shiftr (U a * U b) 64) = evalBin BMulHi a b.
Proof. unfold evalBin,wordModulus. rewrite Z.shiftr_div_pow2 by lia. reflexivity. Qed.

Theorem binInstr_correct A op ls n s (Q : A -> Prop) next jump :
  (forall t, Result s t (resultReg op) (evalBin op (regs s RAX) (regs s RCX)) -> All Q (next t)) ->
  All Q (interp ls n (binInstr op) s next jump).
Proof.
  intro K; destruct op; cbn [binInstr interp];
    repeat rewrite readReg64; cbn [readOp]; repeat rewrite readReg64;
    repeat rewrite writeReg64; cbn [All undefinedProduct].
  - apply K. cbn [resultReg evalBin]. rewrite add_comm. apply result_one.
  - apply K. apply result_one.
  - intros sf zf af pf; apply K; apply result_one_flags_after.
  - intro af. try rewrite writeReg64. apply K; apply result_one.
  - intro af. try rewrite writeReg64. apply K; apply result_one.
  - intro af. try rewrite writeReg64. apply K; apply result_one.
  - cbn [shiftCount]. destruct (Z.eqb (U (regs s RCX) mod 64) 0) eqn:E.
    + try rewrite writeReg64. apply K. cbn [resultReg evalBin]. apply Z.eqb_eq in E.
      rewrite E,Z.shiftl_0_r,W_U. apply result_one_no_flags.
    + cbn [All]. intro af. destruct (Z.eqb (U (regs s RCX) mod 64) 1).
      * try rewrite writeReg64. apply K; apply result_one.
      * cbn [All]. intro ofl. try rewrite writeReg64. apply K; apply result_one.
  - cbn [shiftCount]. destruct (Z.eqb (U (regs s RCX) mod 64) 0) eqn:E.
    + try rewrite writeReg64. apply K. cbn [resultReg evalBin]. apply Z.eqb_eq in E.
      rewrite E,Z.shiftr_0_r,W_U. apply result_one_no_flags.
    + cbn [All]. intro af. destruct (Z.eqb (U (regs s RCX) mod 64) 1).
      * try rewrite writeReg64. apply K; apply result_one.
      * cbn [All]. intro ofl. try rewrite writeReg64. apply K; apply result_one.
  - intros sf zf af pf; apply K. rewrite <-mulhi_shift. apply result_two.
Qed.

Theorem binCode_correct program (h : Host program) op k s Q :
  Segment program k (binCode op) ->
  (forall t, Result s t RAX (evalBin op (regs s RAX) (regs s RCX)) ->
    Eventually (hostExecutable h) Q
      (State t (addrOf h (k + List.length (binCode op))))) ->
  Eventually (hostExecutable h) Q (State s (addrOf h k)).
Proof.
  intros C K.
  assert (F : fetch (hostExecutable h) (addrOf h k) =
      Some (binInstr op,addrOf h (Datatypes.S k))).
  { apply instructionAt.
    assert (E : nth_error (binCode op) 0 = Some (Instruction (binInstr op))) by (destruct op; reflexivity).
    pose proof (C 0%nat _ E) as H. now rewrite Nat.add_0_r in H. }
  eapply ev_instruction; [exact F|]. apply binInstr_correct. intros t R.
  destruct op; cbn [binCode List.length] in K;
    try (replace (k+1)%nat with (Datatypes.S k) in K by lia);
    try (apply K; exact R).
  replace (k+2)%nat with (Datatypes.S (Datatypes.S k)) in K by lia.
  eapply ev_movRR.
  - eapply segment_instruction. exact (segment_tail C).
  - apply K. apply result_move_hi. exact R.
Qed.
Print Assumptions binCode_correct.
End X64CompilerBin.
