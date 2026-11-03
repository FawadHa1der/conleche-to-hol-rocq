(** Exact bulk-copy and byte-scan instruction sequences from the pinned
    compiler. Source operand well-formedness and loop refinement are separate
    obligations; the code uses the real memory operations and branches. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse AguaL AguaLCompilerLeaf AguaLOperands
  AguaLCompileExpr AguaLCompileContext.
Import ListNotations X64Words X64 X64Parse AguaLCompilerLeaf AguaLOperands AguaLCompileExpr AguaLCompileContext.
Open Scope Z_scope.
Open Scope list_scope.
Set Implicit Arguments.
Module AguaLCompileBlocks.
Definition opnd c e := match simpleOp (leafContext (exprContext c)) e with Some o=>o|None=>Imm 0 end.
Definition tierBlk r := [Instruction (Bin And (Reg r) (Imm 1));Instruction (Shift Shl (Reg r) (CImm 3));
  Instruction (Bin Add (Reg r) (RM (Reg R15)))].
Definition warrDesc c r a := match a with
  | AguaL.Plain _=>([],R15)|AguaL.Tier _ t=>([Instruction (Mov64 (Reg r) (opnd c t))]++tierBlk r,r) end.
Definition warrArray a := match a with AguaL.Plain a|AguaL.Tier a _=>a end.
Definition lenChk c o n := [Instruction (Cmp (Reg RAX) (opnd c n));jcc CB "ca_error"%string;
  Instruction (Bin Sub (Reg RAX) (opnd c n));Instruction (Cmp (Reg RAX) (opnd c o));jcc CB "ca_error"%string].
Definition wordPtr c r desc a o := [movRM r (slot desc (tWordBase (tab c) (AguaL.tier0 a)));
  Instruction (Mov64 (Reg RAX) (opnd c o));Instruction (Shift Shl (Reg RAX) (CImm 3));
  Instruction (Bin Add (Reg RAX) (RM (Reg r)));movRR r RAX].
Definition copy64Loop begin endAddr := [Label begin;movRM RAX (slot RCX 0);movMR (slot RDX 0) RAX;
  Instruction (Bin Add (Reg RCX) (Imm 8));Instruction (Bin Add (Reg RDX) (Imm 8));
  Instruction (Cmp (Reg RCX) (RM (Mem endAddr)));jcc CB begin].
Definition copy64Code c path d di s si n :=
  fst (warrDesc c RCX s)++[movRM RAX (slot (snd (warrDesc c RCX s)) (tWordLength (tab c) (AguaL.tier0 (warrArray s))))]++
  lenChk c si n++wordPtr c RCX (snd (warrDesc c RCX s)) (warrArray s) si++
  fst (warrDesc c RDX d)++[movRM RAX (slot (snd (warrDesc c RDX d)) (tWordLength (tab c) (AguaL.tier0 (warrArray d))))]++
  lenChk c di n++wordPtr c RDX (snd (warrDesc c RDX d)) (warrArray d) di++
  [Instruction (Mov64 (Reg RAX) (opnd c n));Instruction (Shift Shl (Reg RAX) (CImm 3));
   Instruction (Bin Add (Reg RAX) (RM (Reg RCX)));movMR (tmp (exprContext c) 0) RAX;
   Instruction (Cmp (Reg RCX) (RM (Mem (tmp (exprContext c) 0))));jcc CAE (label c path "X"%string)]++
  copy64Loop (label c path "L"%string) (tmp (exprContext c) 0)++[Label (label c path "X"%string)].
Definition copy8wLoop begin endAddr := [Label begin;Instruction (MovZX8 RAX (slot RCX 0));movMR (slot RDX 0) RAX;
  Instruction (Bin Add (Reg RCX) (Imm 1));Instruction (Bin Add (Reg RDX) (Imm 8));
  Instruction (Cmp (Reg RCX) (RM (Mem endAddr)));jcc CB begin].
Definition copy8wCode c path d di s si n := [srcLen (exprContext c) RAX s]++lenChk c si n++
  [srcBase (exprContext c) s;Instruction (Mov64 (Reg RAX) (opnd c si));Instruction (Bin Add (Reg RAX) (RM (Reg RCX)));movRR RCX RAX]++
  fst (warrDesc c RDX d)++[movRM RAX (slot (snd (warrDesc c RDX d)) (tWordLength (tab c) (AguaL.tier0 (warrArray d))))]++
  lenChk c di n++wordPtr c RDX (snd (warrDesc c RDX d)) (warrArray d) di++
  [Instruction (Mov64 (Reg RAX) (opnd c n));Instruction (Bin Add (Reg RAX) (RM (Reg RCX)));movMR (tmp (exprContext c) 0) RAX;
   Instruction (Cmp (Reg RCX) (RM (Mem (tmp (exprContext c) 0))));jcc CAE (label c path "X"%string)]++
  copy8wLoop (label c path "L"%string) (tmp (exprContext c) 0)++[Label (label c path "X"%string)].
Definition scanLoop begin finish off endOp := [Label begin;
  Instruction (MovZX8 RDX (Addr RCX (Some (RAX,Sc1)) 0));Instruction (MovZX8 RDX (Addr R15 (Some (RDX,Sc1)) off));
  Instruction (Cmp (Reg RDX) (Imm 0));jcc CNE finish;Instruction (Bin Add (Reg RAX) (Imm 1));
  Instruction (Cmp (Reg RAX) endOp);jcc CB begin].
Definition scan8Code c path s i e classes :=
  [srcLen (exprContext c) RDX s;Instruction (Mov64 (Reg RAX) (opnd c e));Instruction (Cmp (Reg RAX) (RM (Reg RDX)));
   jcc CA "ca_error"%string;Instruction (Mov64 (Reg RAX) (opnd c i));Instruction (Cmp (Reg RAX) (opnd c e));jcc CA "ca_error"%string;
   srcBase (exprContext c) s;Instruction (Cmp (Reg RAX) (opnd c e));jcc CAE (label c path "X"%string)]++
  scanLoop (label c path "L"%string) (label c path "X"%string) (romOffset (exprContext c) classes) (opnd c e)++[Label (label c path "X"%string)].
End AguaLCompileBlocks.
