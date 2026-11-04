(** The function induction predicate for the source-fuel proof. Compiler
    composition uses this predicate only for a smaller fuel index; the
    final induction must construct it, not assume it as an oracle. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Layout AguaL AguaLCompileContext AguaLCompileFunction AguaLFunctionTrees AguaLTable
  AguaLDeclaredHeap AguaLInitialFlow AguaLWFCalleeEntry AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalFrame AguaLStatementPost
  AguaLFunctionReturnContract AguaLNoCallFunctionComplete.
Import X64Words X64 X64Layout AguaLCompileContext AguaLCompileFunction AguaLFunctionTrees AguaLTable
  AguaLDeclaredHeap AguaLInitialFlow AguaLWFCalleeEntry AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalFrame AguaLStatementPost
  AguaLFunctionReturnContract AguaLNoCallFunctionComplete.
Set Implicit Arguments.
Module AguaLFunctionSimulation.
Definition FunctionSimAt prog (h:Host prog) G p entryName fuel := forall f fd,
  AguaL.lookup p f=Some fd ->
  let stacks:=stackTable entryName p in
  let c:=functionContext (projectTable (layoutTable G)) (nres (layoutTable G)) (resultsTable p) stacks f fd in
  forall m d vs target,MemRel G m (dmem d) -> DeclaredHeap (layoutTable G) m ->
  MinimumTable (layoutTable G) (AguaL.State m (AguaL.localsInit vs)) -> U (regs d R15)=Z.of_nat (tableAddress G) ->
  FrameBounds G d 0 -> List.length vs=AguaL.nparams fd -> IncomingABI fd vs d -> UncheckedSpace G c stacks f fd d ->
  (U (regs d R14)<Z.of_nat fuel)%Z -> load 8 (dmem d) (regs d RSP)=Some (U target) ->
  forall k K,Segment prog k (compileFunction (projectTable (layoutTable G)) (nres (layoutTable G)) (resultsTable p) stacks f fd) ->
  FunctionExitConts G c 0 d (AguaL.exec p fuel (AguaL.body fd) (AguaL.State m (AguaL.localsInit vs))) h target K ->
  Eventually (hostExecutable h) K (State d (addrOf h k)).
End AguaLFunctionSimulation.
