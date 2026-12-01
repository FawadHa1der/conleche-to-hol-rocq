(** A completed query supplies its actual result to a mapped-state
    continuation; no result or environment is guessed before the read. *)
From ConLeche Require Import SourceIndex SourceDiagnosticState SourcePromiseQueryProgram SourcePromiseState SourcePromiseMappedState.
Unset Implicit Arguments.
Module SourcePromiseMappedRead.
Module Q:=SourcePromiseQueryProgram.
Module S:=SourcePromiseState.
Module M:=SourcePromiseMappedState.
Theorem exact A B E fe f(program:Q.Program A)value(next:A->S.CheckCM B)(source:A->SourceDiagnosticState.CheckCM E):
 Q.interpret A program(SourceIndex.find fe)(SourceIndex.rawTable fe)=value->
 (forall answer,M.Mapped B E fe f(next answer)(source answer))->
 M.Mapped B E fe f(S.bind(S.reads program)next)(source value).
Proof.
 intros Equal Next;change(M.Mapped B E fe f(S.bind(S.reads program)next)
 (SourceDiagnosticState.bind(SourceDiagnosticState.ret value)source)).
 apply M.bind_same;[rewrite<-Equal;apply S.reads_same|exact Next].
Qed.
End SourcePromiseMappedRead.
Print Assumptions SourcePromiseMappedRead.exact.
