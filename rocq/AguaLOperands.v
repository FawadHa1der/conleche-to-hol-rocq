(** Exact simpleOp/loadInto front end of the upstream compiler. Operand
    observations are derived from concrete register/byte-memory contents. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Proofs X64Layout X64Hoare
  X64Frames AguaL AguaLCompilerLeaf.
Import ListNotations X64Words X64 X64Parse X64Proofs X64Layout X64Hoare X64Frames AguaLCompilerLeaf.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLOperands.
Definition fitsImm32 w := (-2147483648 <=? S w) && (S w <? 2147483648).
Definition simpleOp ctx e := match e with
  | AguaL.Const w=>if fitsImm32 w then Some (Imm (S w)) else None
  | AguaL.Var x=>Some (RM (match allocation ctx x with Some r=>Reg r | None=>Mem (slot RSP (8*Z.of_nat x)) end))
  | AguaL.Glob g=>Some (RM (Mem (slot R15 (globalOffset ctx g))))
  | AguaL.Len8 a=>Some (RM (Mem (slot R15 (len8Offset ctx a))))
  | AguaL.Len64 a=>Some (RM (Mem (slot R15 (len64Offset ctx a))))
  | _=>None end.
Definition loadInto ctx dst e : option (list directive) := match e with
  | AguaL.Const w=>Some [Instruction (Mov64 (Reg dst) (Imm (S w)))]
  | _=>option_map (fun o=>[Instruction (Mov64 (Reg dst) o)]) (simpleOp ctx e) end.
Definition operandValue d o := match o with
  | Imm z=>Some (W z)
  | RM (Reg r)=>Some (regs d r)
  | RM (Mem a)=>option_map W (load 8 (dmem d) (addr d a)) end.
Lemma readOp_value A d o v (next : word -> data -> effect A) Q :
  operandValue d o=Some v -> All Q (next v d) -> All Q (readOp d o next).
Proof.
  intros V N; destruct o as [[r|a]|z]; cbn [operandValue] in V.
  - inversion V; subst; cbn [readOp]; rewrite readReg64; exact N.
  - destruct (load 8 (dmem d) (addr d a)) as [z|] eqn:L; [|discriminate].
    inversion V; subst. cbn [readOp readRM]. apply readMem_wp; exists z; auto.
  - inversion V; subst; exact N.
Qed.
Theorem simpleOp_correct ctx e o l d v : simpleOp ctx e=Some o ->
  AguaL.evalE e l=AguaL.Ok v -> Represents ctx l d -> operandValue d o=Some v.
Proof.
  intros C E R; destruct e; cbn [simpleOp] in C; try discriminate;
    cbn [AguaL.evalE] in E; inversion E; subst v.
  - destruct (fitsImm32 w); [|discriminate]. inversion C; subst o.
    cbn [operandValue]; now rewrite word_signed_roundtrip.
  - pose proof (localsRepresented R n) as L.
    destruct (allocation ctx n); inversion C; subst o; cbn [operandValue].
    + now rewrite L.
    + change (option_map W (load 8 (dmem d) (addr d (slot RSP (8*Z.of_nat n))))=Some (AguaL.locals l n)).
      rewrite L; cbn [option_map]; now rewrite W_U.
  - inversion C; subst o; cbn [operandValue].
    rewrite (byteLengthsRepresented R); cbn [option_map]; now rewrite W_U.
  - inversion C; subst o; cbn [operandValue].
    rewrite (wordLengthsRepresented R); cbn [option_map]; now rewrite W_U.
  - inversion C; subst o; cbn [operandValue].
    rewrite (globalsRepresented R); cbn [option_map]; now rewrite W_U.
Qed.
Lemma loadInto_leaf ctx dst e :
  loadInto ctx dst e=option_map (fun i=>[Instruction i]) (compileLeaf ctx e dst).
Proof. destruct e; reflexivity. Qed.
Theorem loadInto_correct ctx dst e code l d v :
  loadInto ctx dst e=Some code -> AguaL.evalE e l=AguaL.Ok v -> Represents ctx l d ->
  Triple code (fun t=>t=d) (fun t=>t=setReg d dst v).
Proof.
  rewrite loadInto_leaf; destruct (compileLeaf ctx e dst) as [i|] eqn:C; [|discriminate].
  cbn [option_map]; intros E V R; inversion E; subst code.
  intros p h k t K H T N; subst t.
  eapply compileLeaf_correct; [exact C|exact V|exact R|exact H|].
  replace (Datatypes.S k) with (k+1)%nat by lia. apply N; reflexivity.
Qed.
Print Assumptions simpleOp_correct.
Print Assumptions loadInto_correct.
End AguaLOperands.
