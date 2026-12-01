(** Installation programs return a finite local change. Mapping that
    change into a source index preserves errors and successor caches;
    no concrete promise snapshot is embedded in the executed program. *)
From ConLeche Require Import SourceIndex CachedState SourceDiagnosticResult SourceDiagnosticState
 SourcePromiseState SourcePromiseQueryProgram SourcePromiseBranch.
Unset Implicit Arguments.
Module SourcePromiseMappedState.
Module S:=SourcePromiseState.
Module R:=SourceDiagnosticResult.
Module D:=SourceDiagnosticState.
Module Q:=SourcePromiseQueryProgram.
Definition project A B(f:A->B)(result:R.Result(A*CachedState.CState)):=
 R.bind result(fun p=>R.ret(f(fst p),snd p)).
Definition Mapped A B fe(f:A->B)(check:S.CheckCM A)(source:D.CheckCM B):=
 forall cache,project A B f(S.interpret fe check cache)=source cache.
Theorem ret_same A B fe f(value:A):Mapped A B fe f(S.ret value)(D.ret(f value)).
Proof. intro cache;reflexivity. Qed.
Theorem lift_same A B fe f(result:R.Result A):Mapped A B fe f(S.lift result)
 (D.lift(R.bind result(fun value=>R.ret(f value)))).
Proof. intro cache;destruct result;reflexivity. Qed.
Theorem bind_same A B E fe f(first:S.CheckCM A)(source:D.CheckCM A)
 (next:A->S.CheckCM B)(following:A->D.CheckCM E):
 S.Same fe first source->(forall value,Mapped B E fe f(next value)(following value))->
 Mapped B E fe f(S.bind first next)(D.bind source following).
Proof.
 intros First Next cache;unfold S.interpret,S.bind;rewrite Q.bind_interpret.
 unfold S.Same,S.interpret in First;rewrite First;unfold D.bind.
 destruct(source cache)as[error|[value after]];[reflexivity|apply Next].
Qed.
Theorem branch A B fe f query condition yes no sourceYes sourceNo:
 Q.interpret bool query(SourceIndex.find fe)(SourceIndex.rawTable fe)=condition->
 Mapped A B fe f yes sourceYes->Mapped A B fe f no sourceNo->
 Mapped A B fe f(SourcePromiseBranch.choose query yes no)(if condition then sourceYes else sourceNo).
Proof.
 intros Exact Yes No;unfold SourcePromiseBranch.choose.
 change(Mapped A B fe f(S.bind(S.reads query)(fun value=>if value then yes else no))
 (D.bind(D.ret condition)(fun value=>if value then sourceYes else sourceNo))).
 apply bind_same;[rewrite<-Exact;apply S.reads_same|intros[];assumption].
Qed.
End SourcePromiseMappedState.
Print Assumptions SourcePromiseMappedState.bind_same.
Print Assumptions SourcePromiseMappedState.branch.
