(** Exact upstream loadArgs, trampoline and compileProg computations.
    The external entry saves all System V callee-saved registers, switches
    stacks and funnels every outcome through the real POP/RET epilogue. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse AguaL AguaLCompilerLeaf AguaLCompileExpr AguaLCompileContext
  AguaLCompileValues AguaLFunctionTrees AguaLCompileFunction AguaLTable AguaLBce.
Import ListNotations X64Words X64 X64Parse AguaLCompilerLeaf AguaLCompileExpr AguaLCompileContext
  AguaLCompileValues AguaLFunctionTrees AguaLCompileFunction AguaLTable.
Open Scope Z_scope.
Open Scope string_scope.
Open Scope list_scope.
Module AguaLCompileProgram.
Fixpoint loadArgs t i rs := match rs with []=>[]|r::rs=>
  movRM r (slot R15 (args t+8*Z.of_nat i))::loadArgs t (i+1)%nat rs end.
Definition saveOffset t np := args t+8*Z.of_nat np.
Definition trampolineContext t entry := Context (projectTable t) entry 0 "ca_ok" (nres t) (fun _=>nres t)
  false [] None None 0 (Some AguaLBce.AguaLBce.empty).
Definition trampoline t entry c np :=
  [Label "ca_enter";
   movMR (slot RDI (saveOffset t np)) R15;movMR (slot RDI (saveOffset t np+8)) RBX;
   movMR (slot RDI (saveOffset t np+16)) R12;movMR (slot RDI (saveOffset t np+24)) R13;
   Instruction (Push (RM (Reg RBP)));Instruction (Push (RM (Reg R14)));Instruction (Push (RM (Reg RDI)));
   movRR RBP RSP;movRR R15 RDI;movRR R14 RSI;
   movRM RSP (slot R15 0);Instruction (Lea RSI (slot R15 (args t)))]++
  (if (np<=?List.length argRegs)%nat then loadArgs t 0 (firstn np argRegs) else [])++burnFuel++
  [Instruction (Call (functionLabel entry));Instruction (Jump "ca_ok");
   Label "ca_exhausted";movRI RDX (W 1);Instruction (Jump "ca_finish");
   Label "ca_error";movRI RBX (W 0);
   Label "ca_abort";movRR RAX RBX;movRI RDX (W 2);
   Label "ca_finish";movRR RSP RBP;
   Instruction (Pop (Reg R15));
   movRM RBX (slot R15 (saveOffset t np+8));movRM R12 (slot R15 (saveOffset t np+16));
   movRM R13 (slot R15 (saveOffset t np+24));movRM R15 (slot R15 (saveOffset t np));
   Instruction (Pop (Reg R14));Instruction (Pop (Reg RBP));Instruction Ret;
   Label "ca_ok"]++loadRes (trampolineContext t entry) 0 c (nres t-c)%nat++
   [movRI RDX (W 0);Instruction (Jump "ca_finish")].
Definition entryParams p entry := match AguaL.lookup p entry with Some fd=>AguaL.nparams fd|None=>0%nat end.
Definition compileProgramTables t results stacks p entry :=
  trampoline t entry (resultOf results (nres t) entry) (entryParams p entry)++
  compileFunctions (projectTable t) (nres t) results stacks p.
Definition compileProgram t p entry := compileProgramTables t (resultsTable p) (stackTable entry p) p entry.
Lemma loadArgs_length t i rs : List.length (loadArgs t i rs)=List.length rs.
Proof. revert i; induction rs; intro i; cbn [loadArgs List.length]; [reflexivity|rewrite IHrs; reflexivity]. Qed.
Lemma entry_params_lookup p entry fd : AguaL.lookup p entry=Some fd -> entryParams p entry=AguaL.nparams fd.
Proof. intro E; unfold entryParams; rewrite E; reflexivity. Qed.
End AguaLCompileProgram.
