(** The source's separable valueStep executes its actual header/value
    queries, preserving native/trusted dispatch and theorem-body
    noninspection. Completed ordinary value installs agree with the
    full diagnostic installStep in their final observed promise view. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax CoreNative SourceTrustStage SourceIndex SourceCheckerSplit SourceValueInstall
 SourceDiagnosticResult SourceDiagnosticValueInstall SourceDiagnosticRecordInstall SourceDiagnosticGuards
 SourcePromiseQueryProgram SourcePromiseDiagnosticGuards SourceDeferredBase SourceDeferredPromiseLookup
 SourceDeferredPromiseTrace SourcePromiseArrayHistory SourceWorkerView.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePromiseValueQueries.
Module Q:=SourcePromiseQueryProgram.
Module G:=SourcePromiseDiagnosticGuards.
Module R:=SourceDiagnosticResult.
Definition Output:=(ConstantInfo*SourceCheckerSplit.ValueGroup)%type.
Definition guards cv val:=G.bind unit unit(G.header cv)(fun _=>G.value cv val).
Definition wrap(program:Q.Program(R.Result Output)):=Q.bind(R.Result Output)(option(R.Result Output))program
 (fun result=>Q.ret(option(R.Result Output))(Some result)).
Definition valueStep d:Q.Program(option(R.Result Output)):=match d with
 |DeclDefn cv val hint=>if Name_mem(cv_name cv)CoreNative.CoreNative.natOpNames||Name_mem(cv_name cv)CoreNative.CoreNative.natDivModNames
   then Q.ret _ None else wrap(G.bind unit Output(guards cv val)(fun _=>G.pure Output(R.ret(CIDefn cv val hint,SourceValueInstall.group SourceCheckerSplit.DefinitionValue cv val))))
 |DeclThm cv val=>wrap(G.bind unit Output(G.header cv)(fun _=>G.pure Output(R.ret(CIThm cv,SourceValueInstall.group SourceCheckerSplit.TheoremValue cv val))))
 |DeclOpaque cv val=>if Name_mem(cv_name cv)SourceTrustStage.reduceOpNames then Q.ret _ None
   else wrap(G.bind unit Output(guards cv val)(fun _=>G.pure Output(R.ret(CIAxiom cv,SourceValueInstall.group SourceCheckerSplit.OpaqueValue cv val))))
 |_=>Q.ret _ None end.
Theorem guards_exact fe cv val:Q.interpret(R.Result unit)(guards cv val)(SourceIndex.find fe)(SourceIndex.rawTable fe)=
 SourceDiagnosticValueInstall.guards fe cv val.
Proof. unfold guards,SourceDiagnosticValueInstall.guards;rewrite G.bind_exact,G.header_exact,G.value_exact;reflexivity. Qed.
Theorem wrap_exact constants tables program:Q.interpret(option(R.Result Output))(wrap program)constants tables=
 Some(Q.interpret(R.Result Output)program constants tables).
Proof. unfold wrap;rewrite Q.bind_interpret;reflexivity. Qed.
Theorem exact fe d:Q.interpret(option(R.Result Output))(valueStep d)(SourceIndex.find fe)(SourceIndex.rawTable fe)=
 SourceDiagnosticValueInstall.valueStep fe d.
Proof.
 destruct d;cbn[valueStep SourceDiagnosticValueInstall.valueStep];try reflexivity.
 - destruct(Name_mem(cv_name val)CoreNative.CoreNative.natOpNames||Name_mem(cv_name val)CoreNative.CoreNative.natDivModNames);[reflexivity|].
   rewrite wrap_exact,G.bind_exact,guards_exact;reflexivity.
 - rewrite wrap_exact,G.bind_exact,G.header_exact;reflexivity.
 - destruct(Name_mem(cv_name val)SourceTrustStage.reduceOpNames);[reflexivity|].
   rewrite wrap_exact,G.bind_exact,guards_exact;reflexivity.
Qed.
Theorem completed hash base below d states events result out:
 Q.Runs hash base below(option(R.Result Output))(valueStep d)states events result out->SourcePromiseArrayHistory.Good SourceDeferredPromiseLookup.Slot states->
 SourceDiagnosticValueInstall.valueStep(SourceWorkerView.make hash base(SourceDeferredPromiseTrace.snapshot out)below)d=result.
Proof.
 intros Run Good;rewrite<-exact.
 transitivity(Q.interpret(option(R.Result Output))(valueStep d)(SourceDeferredBase.find hash base(SourceDeferredPromiseTrace.snapshot out)below)
 (SourceDeferredBase.findTable hash base(SourceDeferredPromiseTrace.snapshot out)below)).
 - apply Q.congruent;[intro;apply SourceWorkerView.find|intro;apply SourceWorkerView.raw].
 - eapply Q.completed;[exact Run|exact Good].
Qed.
Theorem installed mode fuel pins hash base below d states events ci group out:
 Q.Runs hash base below(option(R.Result Output))(valueStep d)states events(Some(inr(ci,group)))out->SourcePromiseArrayHistory.Good SourceDeferredPromiseLookup.Slot states->
 SourceDiagnosticRecordInstall.installStep mode fuel pins(SourceWorkerView.make hash base(SourceDeferredPromiseTrace.snapshot out)below)d=inr([ci],[],Some group).
Proof. intros Run Good;unfold SourceDiagnosticRecordInstall.installStep;rewrite(completed hash base below d states events _ out Run Good);reflexivity. Qed.
Theorem rejected mode fuel pins hash base below d states events error out:
 Q.Runs hash base below(option(R.Result Output))(valueStep d)states events(Some(inl error))out->SourcePromiseArrayHistory.Good SourceDeferredPromiseLookup.Slot states->
 SourceDiagnosticRecordInstall.installStep mode fuel pins(SourceWorkerView.make hash base(SourceDeferredPromiseTrace.snapshot out)below)d=inl error.
Proof. intros Run Good;unfold SourceDiagnosticRecordInstall.installStep;rewrite(completed hash base below d states events _ out Run Good);reflexivity. Qed.
End SourcePromiseValueQueries.
Print Assumptions SourcePromiseValueQueries.exact.
Print Assumptions SourcePromiseValueQueries.installed.
Print Assumptions SourcePromiseValueQueries.rejected.
