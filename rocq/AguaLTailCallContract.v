(** Tail-call endpoints expose the reused concrete return word and the
    caller's result ABI. The source result here is the invoked body. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import X64Words X64 X64Layout AguaL AguaLCompileContext AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLStatementPost AguaLStatementContract AguaLPhysicalReturn AguaLTailSource.
Import X64Words X64 X64Layout AguaLCompileContext AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLStatementPost AguaLStatementContract AguaLPhysicalReturn AguaLTailSource.
Set Implicit Arguments.
Module AguaLTailCallContract.
Record TailCallConts G caller F d (R:AguaL.result (AguaL.signal*AguaL.state)) prog (h:Host prog) K : Prop := {
  tail_call_success : forall signal t u target,R=AguaL.Ok (signal,t) -> MemRel G (AguaL.heap t) (dmem u) ->
    TPost G F d u -> ResultOut caller (takeResults (resultCount caller) (AguaL.retVal signal)) u ->
    load 8 (dmem u) (address (frameTop d F))=Some (U target) -> Eventually (hostExecutable h) K (State u target);
  tail_call_error : forall err u,R=AguaL.Error err -> PlainError err -> GPost G (frameTop d F) d u ->
    Eventually (hostExecutable h) K (State u (labels (hostExecutable h) "ca_error"%string));
  tail_call_abort : forall value u,R=AguaL.Error (AguaL.Aborted value) -> GPost G (frameTop d F) d u -> regs u RBX=value ->
    Eventually (hostExecutable h) K (State u (labels (hostExecutable h) "ca_abort"%string));
  tail_call_exhausted : forall u,GPost G (frameTop d F) d u ->
    Eventually (hostExecutable h) K (State u (labels (hostExecutable h) "ca_exhausted"%string))
}.
End AguaLTailCallContract.
