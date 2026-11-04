(** Continuation contract for normal/break/error/exhausted exits. Exhaustion
    is always allowed, as in upstream Conts: machine fuel bounds total
    backedges/calls, whereas source exec fuel bounds recursive depth. The
    present control fragment does not yet include return/abort/call exits. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import X64 X64Layout X64Hoare AguaL AguaLCompileContext AguaLCompileStmt AguaLStatementPost AguaLControlFrame.
Import X64 X64Layout X64Hoare AguaLCompileContext AguaLCompileStmt AguaLStatementPost AguaLControlFrame.
Set Implicit Arguments.
Module AguaLControlContract.
Record ControlConts G c F budget d (R:AguaL.result (AguaL.signal*AguaL.state)) prog (h:Host prog) kend K : Prop := {
  control_normal : forall l' u,R=AguaL.Ok (AguaL.Normal,l') -> ControlFrame G c l' u F budget -> SPost G F d u ->
    Eventually (hostExecutable h) K (State u (addrOf h kend));
  control_break : forall l' u,R=AguaL.Ok (AguaL.Broke,l') -> ControlFrame G c l' u F budget -> SPost G F d u ->
    Eventually (hostExecutable h) K (State u (labels (hostExecutable h) (breakLabel c)));
  control_error : forall u,R=AguaL.Error AguaL.OutOfBounds -> GPost G (frameTop d F) d u ->
    Eventually (hostExecutable h) K (State u (labels (hostExecutable h) "ca_error"%string));
  control_exhausted : forall u,GPost G (frameTop d F) d u ->
    Eventually (hostExecutable h) K (State u (labels (hostExecutable h) "ca_exhausted"%string))
}.
Definition ControlRefines G c path p fuel l d F budget s := forall prog (h:Host prog) k K,
  Segment prog k (compileS c path s) ->
  ControlConts G c F budget d (AguaL.step p (AguaL.exec p fuel) s l) h (k+List.length (compileS c path s)) K ->
  Eventually (hostExecutable h) K (State d (addrOf h k)).
Definition ControlExecRefines G c path p fuel l d F budget s := forall prog (h:Host prog) k K,
  Segment prog k (compileS c path s) ->
  ControlConts G c F budget d (AguaL.exec p fuel s l) h (k+List.length (compileS c path s)) K ->
  Eventually (hostExecutable h) K (State d (addrOf h k)).
End AguaLControlContract.
