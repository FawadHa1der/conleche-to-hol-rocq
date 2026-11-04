(** Executable binary-path program compiler and its exact equality with
    the established compiler. This changes computation cost only; the
    emitted directive list and the complete machine theorem are identical. *)
From Stdlib Require Import Lists.List NArith.NArith.
From ConLeche Require Import X64 X64Parse AguaL AguaLCompileContext AguaLCompileValues AguaLCompileStmt
  AguaLFunctionEntry AguaLCompileFunction AguaLCompileProgram AguaLFunctionTrees AguaLTable AguaLBinaryStatements.
Import ListNotations X64 X64Parse AguaLCompileContext AguaLCompileValues AguaLCompileStmt
  AguaLFunctionEntry AguaLCompileFunction AguaLCompileProgram AguaLFunctionTrees AguaLTable AguaLBinaryStatements.
Open Scope list_scope.
Set Implicit Arguments.
Module AguaLBinaryProgram.
Definition functionBodyBinary c fd := tierEntry c++parameterEntry c fd++localEntry c fd++
  compileBinaryS c 0%N (AguaL.body fd)++[Label (endLabel c)]++loadRes c 0 0 (resultCount c)++[Label (returnLabel c)].
Definition compileFunctionBinary table defaultResults results stacks f fd :=
  let c:=functionContext table defaultResults results stacks f fd in
  [Label (functionLabel f)]++functionPrologue c stacks f fd++functionBodyBinary c fd++functionEpilogue fd.
Definition compileFunctionsBinary table defaultResults results stacks p :=
  flat_map (fun ffd=>compileFunctionBinary table defaultResults results stacks (fst ffd) (snd ffd)) p.
Definition compileProgramBinary t p entry :=
  trampoline t entry (resultOf (resultsTable p) (nres t) entry) (entryParams p entry)++
  compileFunctionsBinary (projectTable t) (nres t) (resultsTable p) (stackTable entry p) p.
Theorem binary_function_body_correct c fd : functionBodyBinary c fd=functionBody c fd.
Proof. unfold functionBodyBinary,functionBody,functionBody0; pose proof (binary_statement_correct (AguaL.body fd) c 0) as H; cbn [N.of_nat] in H; rewrite H; reflexivity. Qed.
Theorem binary_function_correct table defaultResults results stacks f fd :
  compileFunctionBinary table defaultResults results stacks f fd=compileFunction table defaultResults results stacks f fd.
Proof. unfold compileFunctionBinary,compileFunction; rewrite binary_function_body_correct; reflexivity. Qed.
Theorem binary_functions_correct table defaultResults results stacks p :
  compileFunctionsBinary table defaultResults results stacks p=compileFunctions table defaultResults results stacks p.
Proof.
  induction p as [|[f fd] p IH]; [reflexivity|].
  change ((compileFunctionBinary table defaultResults results stacks f fd++compileFunctionsBinary table defaultResults results stacks p)=
    (compileFunction table defaultResults results stacks f fd++compileFunctions table defaultResults results stacks p)).
  rewrite binary_function_correct,IH; reflexivity.
Qed.
Theorem binary_program_correct t p entry : compileProgramBinary t p entry=compileProgram t p entry.
Proof. unfold compileProgramBinary,compileProgram,compileProgramTables; rewrite binary_functions_correct; reflexivity. Qed.
Print Assumptions binary_program_correct.
End AguaLBinaryProgram.
