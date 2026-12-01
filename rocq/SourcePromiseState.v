(** Stateful checker operations with actual deferred lookup effects.
    Errors discard the state, binds short-circuit, and eager/flush changes
    retain the existing cache behavior. Interpretation is the complete
    diagnostic StateT, including its successor cache and exact error. *)
From ConLeche Require Import Syntax SourceIndex CachedState SourceDiagnosticResult SourceDiagnosticState SourcePromiseQueryProgram.
Unset Implicit Arguments.
Module SourcePromiseState.
Module Q:=SourcePromiseQueryProgram.
Module R:=SourceDiagnosticResult.
Module D:=SourceDiagnosticState.
Definition CheckCM A:=CachedState.CState->Q.Program(R.Result(A*CachedState.CState)).
Definition ret{A}(value:A):CheckCM A:=fun cache=>Q.ret(R.Result(A*CachedState.CState))(R.ret(value,cache)).
Definition bind{A B}(first:CheckCM A)(next:A->CheckCM B):CheckCM B:=fun cache=>
 Q.bind(R.Result(A*CachedState.CState))(R.Result(B*CachedState.CState))(first cache)(fun result=>match result with
 |inl error=>Q.ret(R.Result(B*CachedState.CState))(inl error)|inr(value,after)=>next value after end).
Definition lift{A}(result:R.Result A):CheckCM A:=fun cache=>Q.ret(R.Result(A*CachedState.CState))(D.lift result cache).
Definition pure{A}(check:D.CheckCM A):CheckCM A:=fun cache=>Q.ret(R.Result(A*CachedState.CState))(check cache).
Definition reads{A}(query:Q.Program A):CheckCM A:=fun cache=>
 Q.bind A(R.Result(A*CachedState.CState))query(fun value=>Q.ret(R.Result(A*CachedState.CState))(R.ret(value,cache))).
Definition flush:CheckCM unit:=pure D.flush.
Definition withEager{A}eager(check:CheckCM A):CheckCM A:=fun cache=>
 let '(saved,start):=CachedState.enterEager eager cache in
 Q.bind(R.Result(A*CachedState.CState))(R.Result(A*CachedState.CState))(check start)(fun result=>
 Q.ret(R.Result(A*CachedState.CState))(R.bind result(fun p=>R.ret(fst p,CachedState.leaveEager(snd p)saved)))).
Definition interpret{A}fe(check:CheckCM A):D.CheckCM A:=fun cache=>
 Q.interpret(R.Result(A*CachedState.CState))(check cache)(SourceIndex.find fe)(SourceIndex.rawTable fe).
Definition Same{A}fe(check:CheckCM A)(source:D.CheckCM A):Prop:=forall cache,interpret fe check cache=source cache.
Theorem ret_same A fe(value:A):Same fe(ret value)(D.ret value).
Proof. intro cache;reflexivity. Qed.
Theorem lift_same A fe(result:R.Result A):Same fe(lift result)(D.lift result).
Proof. intro cache;reflexivity. Qed.
Theorem pure_same A fe(check:D.CheckCM A):Same fe(pure check)check.
Proof. intro cache;reflexivity. Qed.
Theorem bind_same A B fe(first:CheckCM A)(source:D.CheckCM A)(next:A->CheckCM B)(following:A->D.CheckCM B):
 Same fe first source->(forall value,Same fe(next value)(following value))->Same fe(bind first next)(D.bind source following).
Proof.
 intros First Next cache;unfold interpret,bind;rewrite Q.bind_interpret.
 unfold Same,interpret in First,Next;rewrite First;unfold D.bind.
 destruct(source cache)as[error|[value after]];[reflexivity|apply Next].
Qed.
Theorem reads_same A fe(query:Q.Program A):Same fe(reads query)(D.ret(Q.interpret A query(SourceIndex.find fe)(SourceIndex.rawTable fe))).
Proof. intro cache;unfold interpret,reads;rewrite Q.bind_interpret;reflexivity. Qed.
Theorem flush_same fe:Same fe flush D.flush.
Proof. apply pure_same. Qed.
Theorem eager_same A fe eager(check:CheckCM A)(source:D.CheckCM A):Same fe check source->Same fe(withEager eager check)(D.withEager eager source).
Proof.
 intros SameCheck cache;unfold interpret,withEager,D.withEager;destruct(CachedState.enterEager eager cache)as[saved start].
 rewrite Q.bind_interpret;change(R.bind(interpret fe check start)(fun p=>R.ret(fst p,CachedState.leaveEager(snd p)saved))=
 R.bind(source start)(fun p=>R.ret(fst p,CachedState.leaveEager(snd p)saved))).
 rewrite SameCheck;reflexivity.
Qed.
Definition constant name:CheckCM(option ConstantInfo):=reads(Q.constant(option ConstantInfo)name(fun answer=>Q.ret(option ConstantInfo)answer)).
Definition rawTable name:CheckCM(option ProjTable):=reads(Q.table(option ProjTable)name(fun answer=>Q.ret(option ProjTable)answer)).
Definition table name:CheckCM(option ProjTable):=bind(constant name)(fun found=>match found with Some _=>rawTable name|None=>ret None end).
Theorem constant_same fe name:Same fe(constant name)(D.ret(SourceIndex.find fe name)).
Proof. apply reads_same. Qed.
Theorem raw_same fe name:Same fe(rawTable name)(D.ret(SourceIndex.rawTable fe name)).
Proof. apply reads_same. Qed.
Theorem table_same fe name:Same fe(table name)(D.ret(SourceIndex.findTable fe name)).
Proof.
 unfold table;assert(Equal:Same fe(bind(constant name)(fun found=>match found with Some _=>rawTable name|None=>ret None end))
 (D.bind(D.ret(SourceIndex.find fe name))(fun found=>match found with Some _=>D.ret(SourceIndex.rawTable fe name)|None=>D.ret None end))).
 { apply bind_same;[apply constant_same|intros[ci|];[apply raw_same|apply ret_same]]. }
 intro cache;rewrite Equal;unfold SourceIndex.findTable;destruct(SourceIndex.find fe name);reflexivity.
Qed.
Definition query{A}(program:Q.Program(R.Result A)):CheckCM A:=bind(reads program)(fun result=>lift result).
Theorem query_same A fe(program:Q.Program(R.Result A)):Same fe(query program)(D.lift(Q.interpret(R.Result A)program(SourceIndex.find fe)(SourceIndex.rawTable fe))).
Proof. intro cache;unfold query,bind,reads,interpret;rewrite !Q.bind_interpret;reflexivity. Qed.
End SourcePromiseState.
Print Assumptions SourcePromiseState.bind_same.
Print Assumptions SourcePromiseState.eager_same.
Print Assumptions SourcePromiseState.table_same.
