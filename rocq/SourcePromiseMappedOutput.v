(** Pure result repackaging preserves a diagnostic mapped-state
    correspondence, including errors and the exact successor cache. *)
From ConLeche Require Import SourceIndex CachedState SourceDiagnosticResult SourcePromiseQueryProgram SourcePromiseState SourcePromiseMappedState.
Unset Implicit Arguments.
Module SourcePromiseMappedOutput.
Module Q:=SourcePromiseQueryProgram.
Module S:=SourcePromiseState.
Module M:=SourcePromiseMappedState.
Module R:=SourceDiagnosticResult.
Theorem map A B E fe(f:A->B)(g:B->E)(check:S.CheckCM A)source:
 M.Mapped A E fe(fun value=>g(f value))check source->
 M.Mapped B E fe g(S.bind check(fun value=>S.ret(f value)))source.
Proof.
 intros Same cache;specialize(Same cache);unfold S.interpret in Same|-*.
 unfold S.bind;rewrite Q.bind_interpret;unfold M.project in Same|-*.
 destruct(Q.interpret _ (check cache)(SourceIndex.find fe)(SourceIndex.rawTable fe))as[error|[value after]];exact Same.
Qed.
End SourcePromiseMappedOutput.
Print Assumptions SourcePromiseMappedOutput.map.
