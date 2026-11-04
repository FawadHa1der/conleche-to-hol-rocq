(** The real function-body suffix and its external continuations. Normal
    and break completion return the source retVal (the empty result list).
    This interface states observable endpoints, not a machine premise. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse X64Layout X64Hoare
  AguaL AguaLCompileContext AguaLCompileValues AguaLCompileStmt AguaLFunctionEntry AguaLFullFunctionEntry
  AguaLStatementPost AguaLStatementContract AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalReturn.
Import ListNotations X64Words X64 X64Parse X64Layout X64Hoare
  AguaLCompileContext AguaLCompileValues AguaLCompileStmt AguaLFunctionEntry AguaLFullFunctionEntry
  AguaLStatementPost AguaLStatementContract AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalReturn.
Set Implicit Arguments.
Module AguaLFunctionBodyContract.
Definition functionCommands c fd := compileS c 0 (AguaL.body fd)++[Label (endLabel c)]++
  loadRes c 0 0 (resultCount c)++[Label (returnLabel c)].
Lemma function_body_split c fd : functionBody c fd=functionInitialization c fd++functionCommands c fd.
Proof. unfold functionBody,functionBody0,functionInitialization,functionCommands; rewrite !app_assoc; reflexivity. Qed.
Record FunctionConts G c F d (R:AguaL.result (AguaL.signal*AguaL.state)) prog (h:Host prog) kend K : Prop := {
  function_success : forall signal l' u,R=AguaL.Ok (signal,l') -> MemRel G (AguaL.heap l') (dmem u) ->
    SPost G F d u -> ResultOut c (AguaL.retVal signal) u -> Eventually (hostExecutable h) K (State u (addrOf h kend));
  function_error : forall e u,R=AguaL.Error e -> PlainError e -> GPost G (frameTop d F) d u ->
    Eventually (hostExecutable h) K (State u (labels (hostExecutable h) "ca_error"%string));
  function_abort : forall v u,R=AguaL.Error (AguaL.Aborted v) -> GPost G (frameTop d F) d u -> regs u RBX=v ->
    Eventually (hostExecutable h) K (State u (labels (hostExecutable h) "ca_abort"%string));
  function_exhausted : forall u,GPost G (frameTop d F) d u ->
    Eventually (hostExecutable h) K (State u (labels (hostExecutable h) "ca_exhausted"%string))
}.
Definition FunctionCommandsRefines G c p fuel l d F fd := forall prog (h:Host prog) k K,
  Segment prog k (functionCommands c fd) ->
  FunctionConts G c F d (AguaL.exec p fuel (AguaL.body fd) l) h (k+List.length (functionCommands c fd)) K ->
  Eventually (hostExecutable h) K (State d (addrOf h k)).
End AguaLFunctionBodyContract.
