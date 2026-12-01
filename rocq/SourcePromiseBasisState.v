(** The basis query program implements the complete stateful source
    branch, retaining the caller's cache and ordered local additions. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceIndex SourceIndexBelow CachedState
 SourceDiagnosticResult SourceDiagnosticState SourceDiagnosticBasis SourcePromiseBasisQueries
 SourcePromiseState SourcePromiseMappedState SourcePromiseLocalIndex SourcePromiseQueryProgram.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePromiseBasisState.
Module S:=SourcePromiseState.
Module M:=SourcePromiseMappedState.
Module L:=SourcePromiseLocalIndex.
Module Q:=SourcePromiseQueryProgram.
Module R:=SourceDiagnosticResult.
Theorem query fe program source:
 (forall cache,source cache=SourcePromiseBasisQueries.finish fe cache
 (Q.interpret SourcePromiseBasisQueries.Result program(SourceIndex.find fe)(SourceIndex.rawTable fe)))->
 M.Mapped (list ConstantInfo)SourceIndex.Indexed fe(L.extend fe)(S.query program)source.
Proof.
 intros Exact cache;rewrite Exact;unfold M.project;rewrite S.query_same.
 change(R.bind(SourceDiagnosticState.lift(Q.interpret SourcePromiseBasisQueries.Result program
 (SourceIndex.find fe)(SourceIndex.rawTable fe))cache)(fun p=>R.ret(L.extend fe(fst p),snd p))=
 SourcePromiseBasisQueries.finish fe cache(Q.interpret SourcePromiseBasisQueries.Result program
 (SourceIndex.find fe)(SourceIndex.rawTable fe))).
 destruct(Q.interpret SourcePromiseBasisQueries.Result program(SourceIndex.find fe)(SourceIndex.rawTable fe));reflexivity.
Qed.
Theorem check fe kind:SourceIndexBelow.Below fe->
 M.Mapped (list ConstantInfo)SourceIndex.Indexed fe(L.extend fe)(S.query(SourcePromiseBasisQueries.check[]kind))
 (SourceDiagnosticBasis.check fe kind).
Proof. intro Below;apply query;intro cache;exact(SourcePromiseBasisQueries.check_source fe[]kind cache Below). Qed.
Theorem quotient fe kind cv:SourceIndexBelow.Below fe->
 M.Mapped (list ConstantInfo)SourceIndex.Indexed fe(L.extend fe)(S.query(SourcePromiseBasisQueries.quotient[]kind cv))
 (SourceDiagnosticBasis.quotient fe kind cv).
Proof. intro Below;apply query;intro cache;exact(SourcePromiseBasisQueries.quotient_source fe[]kind cv cache Below). Qed.
End SourcePromiseBasisState.
Print Assumptions SourcePromiseBasisState.check.
Print Assumptions SourcePromiseBasisState.quotient.
