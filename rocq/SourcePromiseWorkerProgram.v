(** The whole actual worker executes valueStep first and then the
    complete immediate dispatch. No declaration selector or supplied
    source snapshot is left as a correspondence premise. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceIndex SourceIndexBelow SourceRecordInstall CachedState
 SourceDiagnosticResult SourceDiagnosticRecordInstall SourceDiagnosticValueInstall SourcePromiseQueryProgram SourcePromiseState
 SourcePromiseValueQueries SourcePromiseChange SourcePromiseImmediate SourcePromiseMappedState.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePromiseWorkerProgram.
Module Q:=SourcePromiseQueryProgram.
Module R:=SourceDiagnosticResult.
Definition Result:=R.Result SourceRecordInstall.Output.
Definition value(result:R.Result SourcePromiseValueQueries.Output):Result:=match result with
 |inl error=>inl error|inr(ci,group)=>R.ret([ci],[],Some group)end.
Definition program mode fuel pins d:Q.Program Result:=
 Q.bind(option(R.Result SourcePromiseValueQueries.Output))Result(SourcePromiseValueQueries.valueStep d)(fun selected=>
 match selected with Some result=>Q.ret Result(value result)|None=>
 Q.bind SourcePromiseChange.Result Result(SourcePromiseImmediate.step mode fuel pins d CachedState.empty)
 (fun result=>Q.ret Result(SourcePromiseChange.expanded result))end).
Theorem exact mode fuel pins fe d:SourceIndexBelow.Below fe->SourceIndex.environment fe=Env_empty->
 Q.interpret Result(program mode fuel pins d)(SourceIndex.find fe)(SourceIndex.rawTable fe)=
 SourceDiagnosticRecordInstall.installStep mode fuel pins fe d.
Proof.
 intros Below Empty;unfold program;rewrite Q.bind_interpret,SourcePromiseValueQueries.exact.
 unfold SourceDiagnosticRecordInstall.installStep.
 destruct(SourceDiagnosticValueInstall.valueStep fe d)as[[error|[ci group]]|];try reflexivity.
 rewrite Q.bind_interpret;cbn[Q.interpret].
 pose proof(SourcePromiseImmediate.same mode fuel pins fe d Below CachedState.empty)as Same.
 rewrite<-Same;change(SourcePromiseChange.expanded
 (Q.interpret SourcePromiseChange.Result(SourcePromiseImmediate.step mode fuel pins d CachedState.empty)
 (SourceIndex.find fe)(SourceIndex.rawTable fe))=
 SourcePromiseChange.output(SourcePromiseMappedState.project SourcePromiseChange.Change SourceIndex.Indexed
 (SourcePromiseChange.realize fe)(SourcePromiseState.interpret fe(SourcePromiseImmediate.step mode fuel pins d)CachedState.empty))).
 symmetry;apply SourcePromiseChange.output_project;exact Empty.
Qed.
End SourcePromiseWorkerProgram.
