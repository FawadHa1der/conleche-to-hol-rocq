(** All concrete checked read suffixes of compileE: bytes, words, packed
    32-bit elements and the two halves of a word. Address arithmetic wraps in
    the machine word, and 32-bit register writes are proved to zero-extend. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Proofs X64Layout X64Frames
  AguaLCompilerLeaf AguaLCompilerLoad AguaLCompilerCompose AguaLCompileExpr.
Import ListNotations X64Words X64 X64Parse X64Proofs X64Layout X64Frames
  AguaLCompilerLeaf AguaLCompilerLoad AguaLCompilerCompose AguaLCompileExpr.
Open Scope string_scope.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLCompilerRead.
Inductive readKind := Read8 | Read64 | Read32 | ReadHalf : bool -> readKind.
Definition readWidth kind := match kind with Read8=>1%nat | Read64=>8%nat | _=>4%nat end.
Definition readScale kind := match kind with Read8=>Sc1 | Read32=>Sc4 | _=>Sc8 end.
Definition readDisp kind : Z := match kind with ReadHalf true=>4 | _=>0 end.
Definition readAddr kind := Addr RCX (Some (RAX,readScale kind)) (readDisp kind).
Definition readInstruction kind := match kind with
  | Read8=>MovZX8 RAX (readAddr kind)
  | Read64=>Mov64 (Reg RAX) (RM (Mem (readAddr kind)))
  | _=>Mov32 (Reg RAX) (Mem (readAddr kind)) end.
Definition readAddress kind baseWord indexWord :=
  W (U baseWord+scaleZ (readScale kind)*U indexWord+readDisp kind).
Definition checkedReadCode kind ln bs := [
  Instruction (Cmp (Reg RAX) (RM (Mem ln)));
  Instruction (JumpIf CAE "ca_error");
  Instruction (Mov64 (Reg RCX) (RM (Mem bs)));
  Instruction (readInstruction kind)].
Lemma ev_movZX8 e Q s n dst a z : fetch e (pc s)=Some (MovZX8 dst a,n) ->
  load 1 (dmem (machine s)) (addr (machine s) a)=Some z ->
  Eventually e Q (State (setReg (machine s) dst (W z)) n) -> Eventually e Q s.
Proof.
  intros F L N; eapply ev_instruction; [exact F|]. cbn [interp]; apply readMem_wp; exists z; auto.
Qed.
Lemma ev_mov32RM e Q s n dst a z : fetch e (pc s)=Some (Mov32 (Reg dst) (Mem a),n) ->
  load 4 (dmem (machine s)) (addr (machine s) a)=Some z ->
  Eventually e Q (State (setReg (machine s) dst (W z)) n) -> Eventually e Q s.
Proof.
  intros F L N; eapply ev_instruction; [exact F|]. cbn [interp readRM].
  apply readMem_wp; exists z; split; [exact L|].
  pose proof (@load_range 4 (dmem (machine s)) (addr (machine s) a) z L) as B.
  change (0<=z<4294967296) in B.
  change (Eventually e Q (State (setReg (machine s) dst (W (U (W z) mod 4294967296))) n)).
  rewrite U_W. rewrite (Z.mod_small z wordModulus) by (unfold wordModulus; lia).
  rewrite (Z.mod_small z 4294967296) by exact B; exact N.
Qed.
Lemma ev_readInstruction e Q s n kind z : fetch e (pc s)=Some (readInstruction kind,n) ->
  load (readWidth kind) (dmem (machine s)) (addr (machine s) (readAddr kind))=Some z ->
  Eventually e Q (State (setReg (machine s) RAX (W z)) n) -> Eventually e Q s.
Proof. destruct kind; [apply ev_movZX8|apply ev_movRM|apply ev_mov32RM|apply ev_mov32RM]. Qed.
Lemma indexed_read_address kind d n b :
  addr (setReg (lengthCompared d n) RCX b) (readAddr kind)=readAddress kind b (regs d RAX).
Proof.
  unfold addr,readAddr,readAddress; cbn [base index displacement regs setReg setFlags lengthCompared].
  rewrite putReg_same,putReg_other by discriminate; f_equal; ring.
Qed.
Theorem checkedReadCode_correct p (h : Host p) k kind ln bs d n b z Q :
  Segment p k (checkedReadCode kind ln bs) ->
  load 8 (dmem d) (addr d ln)=Some n -> load 8 (dmem d) (addr d bs)=Some (U b) ->
  0<=n<wordModulus -> U (regs d RAX)<n ->
  load (readWidth kind) (dmem d) (readAddress kind b (regs d RAX))=Some z ->
  Eventually (hostExecutable h) Q
    (State (loaded64 d n b (W z)) (addrOf h (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S k)))))) ->
  Eventually (hostExecutable h) Q (State d (addrOf h k)).
Proof.
  intros C L B Bound Index Value N; unfold checkedReadCode in C.
  eapply ev_cmpRM; [eapply segment_instruction; exact C|exact L|].
  change (Eventually (hostExecutable h) Q (State (lengthCompared d n) (addrOf h (Datatypes.S k)))).
  eapply ev_branch; [eapply segment_instruction; exact (segment_tail C)|].
  cbn [machine]; rewrite length_check_in_bounds by assumption.
  eapply ev_movRM; [eapply segment_instruction; exact (segment_tail (segment_tail C))|exact B|].
  rewrite W_U; eapply ev_readInstruction; [eapply segment_instruction; exact (segment_tail (segment_tail (segment_tail C)))| |].
  - cbn [machine]; rewrite indexed_read_address; exact Value.
  - exact N.
Qed.
Lemma checkedRead_frame d n b z : ValueFrame emptyRegion d (loaded64 d n b z) z.
Proof.
  constructor; [constructor|]; unfold loaded64,lengthCompared; cbn [regs dmem zmms setReg setFlags]; try reflexivity.
  intros r H; unfold scratch in H; repeat rewrite putReg_other by tauto; reflexivity.
Qed.
Lemma ldByte_checked ln bs : ldByte ln bs=checkedReadCode Read8 ln bs.
Proof. reflexivity. Qed.
Lemma ldWord_checked ln bs : ldWord ln bs=checkedReadCode Read64 ln bs.
Proof. reflexivity. Qed.
Lemma ld32_checked ln bs : ld32Code RAX RCX RAX ln bs=checkedReadCode Read32 ln bs.
Proof. reflexivity. Qed.
Lemma ld32h_checked ln bs high : ld32hCode RAX RCX RAX ln bs high=checkedReadCode (ReadHalf high) ln bs.
Proof. reflexivity. Qed.
Print Assumptions checkedReadCode_correct.
End AguaLCompilerRead.
