(** Full protected continuation interface matching upstream Conts: normal,
    break, return, plain error, coded abort, exhaustion and tail return.
    The machine/source fuel boundary is unchanged. Representation uses the
    true empty fact map on exits; source forward facts are rebuilt at joins. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Layout X64Hoare AguaL AguaLCompileContext AguaLCompileStmt AguaLStatementPost
  AguaLControlFrame AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalReturn.
Import X64Words X64 X64Layout X64Hoare AguaLCompileContext AguaLCompileStmt AguaLStatementPost
  AguaLControlFrame AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalReturn.
Set Implicit Arguments.
Module AguaLStatementContract.
Definition errorCode e := match e with AguaL.Aborted code=>code|_=>W 0 end.
Definition PlainError e := e<>AguaL.OutOfFuel /\ errorCode e=W 0.
Lemma plain_bounds : PlainError AguaL.OutOfBounds.
Proof. split; [discriminate|reflexivity]. Qed.
Lemma plain_missing f : PlainError (AguaL.NoFunction f).
Proof. split; [discriminate|reflexivity]. Qed.
Lemma plain_abort v : PlainError (AguaL.Aborted v) <-> v=W 0.
Proof. unfold PlainError,errorCode; split; [tauto|intro Eq; split; [discriminate|exact Eq]]. Qed.
Record StatementConts G c F budget d (R:AguaL.result (AguaL.signal*AguaL.state)) prog (h:Host prog) kend K : Prop := {
  statement_normal : forall l' u,R=AguaL.Ok (AguaL.Normal,l') -> ControlFrame G c l' u F budget -> SPost G F d u ->
    Eventually (hostExecutable h) K (State u (addrOf h kend));
  statement_break : forall l' u,R=AguaL.Ok (AguaL.Broke,l') -> ControlFrame G c l' u F budget -> SPost G F d u ->
    Eventually (hostExecutable h) K (State u (labels (hostExecutable h) (breakLabel c)));
  statement_return : forall vs l' u,R=AguaL.Ok (AguaL.Returned vs,l') -> MemRel G (AguaL.heap l') (dmem u) ->
    SPost G F d u -> ResultOut c vs u -> Eventually (hostExecutable h) K (State u (labels (hostExecutable h) (returnLabel c)));
  statement_error : forall e u,R=AguaL.Error e -> PlainError e -> GPost G (frameTop d F) d u ->
    Eventually (hostExecutable h) K (State u (labels (hostExecutable h) "ca_error"%string));
  statement_abort : forall v u,R=AguaL.Error (AguaL.Aborted v) -> GPost G (frameTop d F) d u -> regs u RBX=v ->
    Eventually (hostExecutable h) K (State u (labels (hostExecutable h) "ca_abort"%string));
  statement_exhausted : forall u,GPost G (frameTop d F) d u ->
    Eventually (hostExecutable h) K (State u (labels (hostExecutable h) "ca_exhausted"%string));
  statement_tail : forall Fw,tailFrame c=Some Fw -> Fw=F /\ forall vs l' u ra,
    R=AguaL.Ok (AguaL.Returned vs,l') -> MemRel G (AguaL.heap l') (dmem u) -> TPost G F d u -> ResultOut c vs u ->
    load 8 (dmem u) (address (frameTop d F))=Some (U ra) -> Eventually (hostExecutable h) K (State u ra)
}.
Definition StatementRefines G c path p fuel l d F budget s := forall prog (h:Host prog) k K,
  Segment prog k (compileS c path s) ->
  StatementConts G c F budget d (AguaL.step p (AguaL.exec p fuel) s l) h (k+List.length (compileS c path s)) K ->
  Eventually (hostExecutable h) K (State d (addrOf h k)).
Definition StatementExecRefines G c path p fuel l d F budget s := forall prog (h:Host prog) k K,
  Segment prog k (compileS c path s) ->
  StatementConts G c F budget d (AguaL.exec p fuel s l) h (k+List.length (compileS c path s)) K ->
  Eventually (hostExecutable h) K (State d (addrOf h k)).
End AguaLStatementContract.
