(** A complete immediate installation returns finite local changes.
    Repackaging constant-only branches preserves errors and caches;
    extraction uses the worker's actually empty local environment. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceIndex CachedState SourceRecordInstall SourceDeltaEffects
 SourceDiagnosticResult SourceDiagnosticState SourcePromiseState SourcePromiseMappedState
 SourcePromiseMappedOutput SourcePromiseLocalIndex.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePromiseChange.
Module S:=SourcePromiseState.
Module R:=SourceDiagnosticResult.
Module M:=SourcePromiseMappedState.
Module L:=SourcePromiseLocalIndex.
Definition Change:=(list ConstantInfo*list ProjTable)%type.
Definition realize fe(change:Change):=SourceIndex.pushTables(snd change)(L.extend fe(fst change)).
Definition constants(check:S.CheckCM(list ConstantInfo)):S.CheckCM Change:=S.bind check(fun added=>S.ret(added,[])).
Theorem constants_same fe check source:
 M.Mapped (list ConstantInfo)SourceIndex.Indexed fe(L.extend fe)check source->
 M.Mapped Change SourceIndex.Indexed fe(realize fe)(constants check)source.
Proof. intro Same;unfold constants;apply SourcePromiseMappedOutput.map;exact Same. Qed.
Definition Result:=R.Result(Change*CachedState.CState).
Definition expanded(result:Result):R.Result SourceRecordInstall.Output:=match result with
 |inl error=>inl error|inr((added,tables),_)=>R.ret(rev added,tables,None)end.
Definition output(result:R.Result(SourceIndex.Indexed*CachedState.CState)):R.Result SourceRecordInstall.Output:=match result with
 |inl error=>inl error|inr(next,_)=>R.ret(rev(env_consts(SourceIndex.environment next)),rev(env_tables(SourceIndex.environment next)),None)end.
Theorem output_project fe result:SourceIndex.environment fe=Env_empty->
 output(M.project Change SourceIndex.Indexed(realize fe)result)=expanded result.
Proof.
 intro Empty;destruct result as[error|[[added tables]cache]];[reflexivity|].
 cbn[M.project R.bind R.ret output expanded];unfold realize;cbn[fst snd].
 rewrite SourceDeltaEffects.tables_consts,SourceDeltaEffects.tables_tables,L.constants,L.tables,Empty.
 cbn[env_consts env_tables];rewrite !app_nil_r,rev_involutive;reflexivity.
Qed.
End SourcePromiseChange.
Print Assumptions SourcePromiseChange.constants_same.
Print Assumptions SourcePromiseChange.output_project.
