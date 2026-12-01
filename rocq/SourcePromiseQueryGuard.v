(** A checked boolean query gates the same source diagnostic. A failed
    guard keeps its full error and does not execute the following stage. *)
From ConLeche Require Import SourceIndex SourceDiagnosticState SourceDiagnosticResult
 SourcePromiseState SourcePromiseQueryProgram SourcePromiseReadBind.
Unset Implicit Arguments.
Module SourcePromiseQueryGuard.
Module S:=SourcePromiseState.
Module Q:=SourcePromiseQueryProgram.
Module R:=SourceDiagnosticResult.
Module D:=SourceDiagnosticState.
Definition guard query kind site text:=S.bind(S.reads query)(fun condition=>S.lift(R.guard condition kind site text)).
Theorem same fe query condition kind site text:
 Q.interpret bool query(SourceIndex.find fe)(SourceIndex.rawTable fe)=condition->
 S.Same fe(guard query kind site text)(D.lift(R.guard condition kind site text)).
Proof.
 intro Exact;unfold guard;eapply(SourcePromiseReadBind.exact bool unit fe query condition
 (fun value=>S.lift(R.guard value kind site text))(fun value=>D.lift(R.guard value kind site text)));
 [exact Exact|intro;apply S.lift_same].
Qed.
End SourcePromiseQueryGuard.
Print Assumptions SourcePromiseQueryGuard.same.
