(** Local installation data can replace an indexed source result while
    binding its continuation. The same successor cache and every error
    are preserved, without equality of functions or a semantic callback. *)
From ConLeche Require Import SourcePromiseState SourcePromiseMappedState SourcePromiseQueryProgram
 SourceDiagnosticState SourceDiagnosticResult.
Unset Implicit Arguments.
Module SourcePromiseMappedBind.
Module S:=SourcePromiseState.
Module M:=SourcePromiseMappedState.
Module Q:=SourcePromiseQueryProgram.
Module D:=SourceDiagnosticState.
Module R:=SourceDiagnosticResult.
Theorem bind A B E F fe(f:A->B)(g:E->F)(first:S.CheckCM A)(source:D.CheckCM B)
 (next:A->S.CheckCM E)(following:B->D.CheckCM F):
 M.Mapped A B fe f first source->
 (forall value,M.Mapped E F fe g(next value)(following(f value)))->
 M.Mapped E F fe g(S.bind first next)(D.bind source following).
Proof.
 intros First Next cache;unfold S.interpret,S.bind,D.bind;rewrite Q.bind_interpret.
 unfold M.Mapped,S.interpret in First;rewrite<-(First cache).
 unfold M.project;destruct(Q.interpret _ (first cache)_ _)as[error|[value after]];[reflexivity|apply Next].
Qed.
Theorem same A B E fe(f:A->B)(first:S.CheckCM A)(source:D.CheckCM B)
 (next:A->S.CheckCM E)(following:B->D.CheckCM E):
 M.Mapped A B fe f first source->
 (forall value,S.Same fe(next value)(following(f value)))->
 S.Same fe(S.bind first next)(D.bind source following).
Proof.
 intros First Next cache;unfold S.interpret,S.bind,D.bind;rewrite Q.bind_interpret.
 unfold M.Mapped,S.interpret in First;rewrite<-(First cache).
 unfold M.project;destruct(Q.interpret _ (first cache)_ _)as[error|[value after]];[reflexivity|apply Next].
Qed.
End SourcePromiseMappedBind.
Print Assumptions SourcePromiseMappedBind.bind.
Print Assumptions SourcePromiseMappedBind.same.
