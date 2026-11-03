(** Exact function-entry code and body layout from pinned Compile.lean.
    The function context is supplied here; its whole-program construction
    and the prologue/epilogue are separate obligations. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse AguaL AguaLCompilerLeaf AguaLCompileExpr AguaLGen AguaLCompileContext AguaLCompileValues AguaLCompileStmt AguaLDefAssign.
Import ListNotations X64Words X64 X64Parse AguaLCompilerLeaf AguaLCompileExpr AguaLGen AguaLCompileContext AguaLCompileValues AguaLCompileStmt AguaLDefAssign.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLFunctionEntry.
Fixpoint copyParams i n := match n with O=>[]|Datatypes.S n=>
  [movRM RAX (slot RSI (8*Z.of_nat i));movMR (slot RSP (8*Z.of_nat i)) RAX]++copyParams (i+1)%nat n end.
Fixpoint storeParams c i rs := match rs with []=>[]|r::rs=>
  (match lookupAlloc i (allocation c) with Some _=>[]|None=>[movMR (slot RSP (8*Z.of_nat i)) r] end)++storeParams c (i+1)%nat rs end.
Definition zeroLocal c j := match lookupAlloc j (allocation c) with
  Some r=>movRI r (W 0)|None=>Instruction (Mov64 (Mem (slot RSP (8*Z.of_nat j))) (Imm 0)) end.
Fixpoint zeroLocals c need j n := match n with O=>[]|Datatypes.S n=>
  (if contains j need then [zeroLocal c j] else [])++zeroLocals c need (j+1)%nat n end.
Definition tierEntry c := match tierVariable c with
  Some x=>[movRR RSI (nth x argRegs RDI);Instruction (Bin And (Reg RSI) (Imm 1))]|None=>[] end.
Definition parameterEntry c fd := if (AguaL.nparams fd<=?List.length argRegs)%nat
  then storeParams c 0 (firstn (AguaL.nparams fd) argRegs) else copyParams 0 (AguaL.nparams fd).
Definition localEntry c fd := zeroLocals c (needZero (AguaL.nparams fd) (AguaL.body fd))
  (AguaL.nparams fd) (AguaL.nlocals fd-AguaL.nparams fd).
Definition functionBody0 c fd := parameterEntry c fd ++ localEntry c fd ++ compileS c 0 (AguaL.body fd) ++
  [Label (endLabel c)]++loadRes c 0 0 (resultCount c)++[Label (returnLabel c)].
Definition functionBody c fd := tierEntry c++functionBody0 c fd.
End AguaLFunctionEntry.
