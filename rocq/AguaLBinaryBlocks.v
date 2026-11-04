(** Binary labels for the identical bulk-copy and byte-scan blocks. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse AguaL AguaLCompilerLeaf AguaLOperands
  AguaLCompileExpr AguaLCompileContext AguaLCompileBlocks AguaLBinaryLabels.
Import ListNotations X64Words X64 X64Parse AguaLCompilerLeaf AguaLOperands AguaLCompileExpr AguaLCompileContext AguaLCompileBlocks AguaLBinaryLabels.
Open Scope Z_scope.
Open Scope list_scope.
Set Implicit Arguments.
Module AguaLBinaryBlocks.
Definition copy64CodeBinary c path d di s si n :=
  fst (warrDesc c RCX s)++[movRM RAX (slot (snd (warrDesc c RCX s)) (tWordLength (tab c) (AguaL.tier0 (warrArray s))))]++
  lenChk c si n++wordPtr c RCX (snd (warrDesc c RCX s)) (warrArray s) si++
  fst (warrDesc c RDX d)++[movRM RAX (slot (snd (warrDesc c RDX d)) (tWordLength (tab c) (AguaL.tier0 (warrArray d))))]++
  lenChk c di n++wordPtr c RDX (snd (warrDesc c RDX d)) (warrArray d) di++
  [Instruction (Mov64 (Reg RAX) (opnd c n));Instruction (Shift Shl (Reg RAX) (CImm 3));
   Instruction (Bin Add (Reg RAX) (RM (Reg RCX)));movMR (tmp (exprContext c) 0) RAX;
   Instruction (Cmp (Reg RCX) (RM (Mem (tmp (exprContext c) 0))));jcc CAE (binaryLabel c path "X"%string)]++
  copy64Loop (binaryLabel c path "L"%string) (tmp (exprContext c) 0)++[Label (binaryLabel c path "X"%string)].
Definition copy8wCodeBinary c path d di s si n := [srcLen (exprContext c) RAX s]++lenChk c si n++
  [srcBase (exprContext c) s;Instruction (Mov64 (Reg RAX) (opnd c si));Instruction (Bin Add (Reg RAX) (RM (Reg RCX)));movRR RCX RAX]++
  fst (warrDesc c RDX d)++[movRM RAX (slot (snd (warrDesc c RDX d)) (tWordLength (tab c) (AguaL.tier0 (warrArray d))))]++
  lenChk c di n++wordPtr c RDX (snd (warrDesc c RDX d)) (warrArray d) di++
  [Instruction (Mov64 (Reg RAX) (opnd c n));Instruction (Bin Add (Reg RAX) (RM (Reg RCX)));movMR (tmp (exprContext c) 0) RAX;
   Instruction (Cmp (Reg RCX) (RM (Mem (tmp (exprContext c) 0))));jcc CAE (binaryLabel c path "X"%string)]++
  copy8wLoop (binaryLabel c path "L"%string) (tmp (exprContext c) 0)++[Label (binaryLabel c path "X"%string)].
Definition scan8CodeBinary c path s i e classes :=
  [srcLen (exprContext c) RDX s;Instruction (Mov64 (Reg RAX) (opnd c e));Instruction (Cmp (Reg RAX) (RM (Reg RDX)));
   jcc CA "ca_error"%string;Instruction (Mov64 (Reg RAX) (opnd c i));Instruction (Cmp (Reg RAX) (opnd c e));jcc CA "ca_error"%string;
   srcBase (exprContext c) s;Instruction (Cmp (Reg RAX) (opnd c e));jcc CAE (binaryLabel c path "X"%string)]++
  scanLoop (binaryLabel c path "L"%string) (binaryLabel c path "X"%string) (romOffset (exprContext c) classes) (opnd c e)++[Label (binaryLabel c path "X"%string)].

Lemma copy64_binary_correct c path d di s si n :
  copy64CodeBinary c (N.of_nat path) d di s si n=copy64Code c path d di s si n.
Proof. unfold copy64CodeBinary,copy64Code; rewrite !binary_label_nat; reflexivity. Qed.
Lemma copy8w_binary_correct c path d di s si n :
  copy8wCodeBinary c (N.of_nat path) d di s si n=copy8wCode c path d di s si n.
Proof. unfold copy8wCodeBinary,copy8wCode; rewrite !binary_label_nat; reflexivity. Qed.
Lemma scan8_binary_correct c path s i e classes :
  scan8CodeBinary c (N.of_nat path) s i e classes=scan8Code c path s i e classes.
Proof. unfold scan8CodeBinary,scan8Code; rewrite !binary_label_nat; reflexivity. Qed.
Print Assumptions scan8_binary_correct.
End AguaLBinaryBlocks.
