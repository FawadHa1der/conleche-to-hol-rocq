(** A successful deferred read feeds its observed value directly to the
    continuation. The correspondence retains exact cache state and does
    not assume values for reads in unselected branches. *)
From ConLeche Require Import SourceIndex SourceDiagnosticState SourcePromiseQueryProgram SourcePromiseState.
Unset Implicit Arguments.
Module SourcePromiseReadBind.
Module Q:=SourcePromiseQueryProgram.
Module S:=SourcePromiseState.
Module D:=SourceDiagnosticState.
Theorem same A B fe(program:Q.Program A)(next:A->S.CheckCM B)(source:A->D.CheckCM B):
 (forall value,S.Same fe(next value)(source value))->
 S.Same fe(S.bind(S.reads program)next)(source(Q.interpret A program(SourceIndex.find fe)(SourceIndex.rawTable fe))).
Proof.
 intro Next;exact(S.bind_same A B fe(S.reads program)
 (D.ret(Q.interpret A program(SourceIndex.find fe)(SourceIndex.rawTable fe)))next source(S.reads_same A fe program)Next).
Qed.
Theorem exact A B fe(program:Q.Program A)value(next:A->S.CheckCM B)(source:A->D.CheckCM B):
 Q.interpret A program(SourceIndex.find fe)(SourceIndex.rawTable fe)=value->
 (forall answer,S.Same fe(next answer)(source answer))->S.Same fe(S.bind(S.reads program)next)(source value).
Proof. intros Equal Next;rewrite<-Equal;apply same;exact Next. Qed.
End SourcePromiseReadBind.
Print Assumptions SourcePromiseReadBind.exact.
