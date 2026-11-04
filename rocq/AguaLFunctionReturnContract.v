(** Function-return continuations carry actual RET targets and the complete
    physical caller post. Error endpoints remain explicit and protected. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import X64Words X64 X64Parse X64Layout AguaL AguaLCompileContext AguaLCompileFunction
  AguaLFunctionBodyContract AguaLStatementContract AguaLStatementPost AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalReturn AguaLPhysicalEpilogue.
Import X64Words X64 X64Parse X64Layout AguaLCompileContext AguaLCompileFunction
  AguaLFunctionBodyContract AguaLStatementContract AguaLStatementPost AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalReturn AguaLPhysicalEpilogue.
Set Implicit Arguments.
Module AguaLFunctionReturnContract.
Definition functionTail c fd := (functionCommands c fd++functionEpilogue fd)%list.
Record FunctionExitConts G c F d (R:AguaL.result (AguaL.signal*AguaL.state)) prog (h:Host prog) target K : Prop := {
  function_return_success : forall signal l' u,R=AguaL.Ok (signal,l') -> MemRel G (AguaL.heap l') (dmem u) ->
    TPost G F d u -> ResultOut c (AguaL.retVal signal) u -> Eventually (hostExecutable h) K (State u target);
  function_return_error : forall e u,R=AguaL.Error e -> PlainError e -> GPost G (frameTop d F) d u ->
    Eventually (hostExecutable h) K (State u (labels (hostExecutable h) "ca_error"%string));
  function_return_abort : forall v u,R=AguaL.Error (AguaL.Aborted v) -> GPost G (frameTop d F) d u -> regs u RBX=v ->
    Eventually (hostExecutable h) K (State u (labels (hostExecutable h) "ca_abort"%string));
  function_return_exhausted : forall u,GPost G (frameTop d F) d u ->
    Eventually (hostExecutable h) K (State u (labels (hostExecutable h) "ca_exhausted"%string))
}.
Definition FunctionTailRefines G c p fuel l d fd target := forall prog (h:Host prog) k K,
  Segment prog k (functionTail c fd) ->
  FunctionExitConts G c (physicalFunctionFrame fd) d (AguaL.exec p fuel (AguaL.body fd) l) h target K ->
  Eventually (hostExecutable h) K (State d (addrOf h k)).
End AguaLFunctionReturnContract.
