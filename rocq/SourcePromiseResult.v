(** Full diagnostic results inside deferred query programs. Composition
    preserves short-circuit errors pointwise, without function equality. *)
From ConLeche Require Import SourceIndex SourceDiagnosticResult SourceDiagnosticState
 SourcePromiseQueryProgram SourcePromiseState SourcePromiseMappedState SourcePromiseDiagnosticGuards.
Unset Implicit Arguments.
Module SourcePromiseResult.
Module Q:=SourcePromiseQueryProgram.
Module R:=SourceDiagnosticResult.
Module S:=SourcePromiseState.
Module M:=SourcePromiseMappedState.
Definition Program A:=Q.Program(R.Result A).
Definition pure{A}(result:R.Result A):Program A:=Q.ret _ result.
Definition ret{A}(value:A):Program A:=pure(R.ret value).
Definition bind{A B}(first:Program A)(next:A->Program B):Program B:=SourcePromiseDiagnosticGuards.bind A B first next.
Definition read{A B}(query:Q.Program A)(next:A->Program B):Program B:=Q.bind _ _ query next.
Definition Same{A}fe(program:Program A)(result:R.Result A):Prop:=
 Q.interpret _ program(SourceIndex.find fe)(SourceIndex.rawTable fe)=result.
Definition Mapped A B fe(f:A->B)(program:Program A)(result:R.Result B):Prop:=
 R.bind(Q.interpret _ program(SourceIndex.find fe)(SourceIndex.rawTable fe))(fun value=>R.ret(f value))=result.
Theorem pure_same A fe(result:R.Result A):Same fe(pure result)result.
Proof. reflexivity. Qed.
Theorem bind_same A B fe(first:Program A)source(next:A->Program B)following:
 Same fe first source->(forall value,Same fe(next value)(following value))->
 Same fe(bind first next)(R.bind source following).
Proof.
 unfold Same,bind;intros First Next;rewrite SourcePromiseDiagnosticGuards.bind_exact,First.
 destruct source;[reflexivity|apply Next].
Qed.
Theorem read_same A B fe(query:Q.Program A)value(next:A->Program B)following:
 Q.interpret _ query(SourceIndex.find fe)(SourceIndex.rawTable fe)=value->
 (forall answer,Same fe(next answer)(following answer))->Same fe(read query next)(following value).
Proof. unfold Same,read;intros Exact Next;rewrite Q.bind_interpret,Exact;apply Next. Qed.
Theorem bind_mapped A B E fe f(first:Program A)source(next:A->Program B)following:
 Same fe first source->(forall value,Mapped B E fe f(next value)(following value))->
 Mapped B E fe f(bind first next)(R.bind source following).
Proof.
 unfold Same,Mapped,bind;intros First Next;rewrite SourcePromiseDiagnosticGuards.bind_exact,First.
 destruct source;[reflexivity|apply Next].
Qed.
Theorem query_mapped A B fe f(program:Program A)source:
 Mapped A B fe f program source->M.Mapped A B fe f(S.query program)(SourceDiagnosticState.lift source).
Proof.
 intro Exact;intro cache;rewrite S.query_same.
 unfold M.project,SourceDiagnosticState.lift;unfold Mapped in Exact;rewrite<-Exact.
 destruct(Q.interpret _ program(SourceIndex.find fe)(SourceIndex.rawTable fe));reflexivity.
Qed.
End SourcePromiseResult.
Print Assumptions SourcePromiseResult.bind_mapped.
Print Assumptions SourcePromiseResult.query_mapped.
