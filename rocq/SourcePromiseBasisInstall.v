(** Basis, quotient, pinned inductive and quotient-soundness dispatch
    reaches the complete worker installer. Its output is reconstructed
    from the locally pushed declarations in their actual source order. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceIndex SourceIndexBelow SourcePins CachedState
 SourceDiagnosticResult SourceDiagnosticBasis SourceDiagnosticAxiom SourceDiagnosticImmediate
 SourceDiagnosticExecutable SourceDiagnosticBlockTail SourceDiagnosticRecordInstall SourceDiagnosticInstallPacket SourcePromiseQueryProgram
 SourcePromiseLocalIndex SourcePromiseBasisQueries.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePromiseBasisInstall.
Module Q:=SourcePromiseQueryProgram.
Module B:=SourcePromiseBasisQueries.
Module L:=SourcePromiseLocalIndex.
Module R:=SourceDiagnosticResult.
Definition expanded(result:B.Result):SourceDiagnosticInstallPacket.Result:=match result with
 |inl error=>inl error|inr added=>inr(rev added,[],None)end.
Definition output(result:R.Result(SourceIndex.Indexed*CachedState.CState)):SourceDiagnosticInstallPacket.Result:=match result with
 |inl error=>inl error|inr(next,_)=>inr(rev(env_consts(SourceIndex.environment next)),rev(env_tables(SourceIndex.environment next)),None)end.
Theorem output_finish fe state result:SourceIndex.environment fe=Env_empty->output(B.finish fe state result)=expanded result.
Proof.
 intro Empty;destruct result as[error|added];[reflexivity|].
 cbn[B.finish output expanded];rewrite L.constants,L.tables,Empty;cbn[env_consts env_tables];rewrite app_nil_r;reflexivity.
Qed.
Definition program(d:Declaration):option(Q.Program B.Result):=match d with
 |DeclBasis kind=>Some(B.check[]kind)
 |DeclQuot kind cv=>Some(B.quotient[]kind cv)
 |DeclAxiom cv=>if Name_eqb(cv_name cv)quotSoundName then Some(B.sound[]cv)else None
 |DeclInd block _=>match SourcePins.basisPinHit block with Some kind=>Some(B.check[]kind)|None=>None end
 |_=>None end.
Theorem basis mode fuel pins fe kind:SourceIndexBelow.Below fe->SourceIndex.environment fe=Env_empty->
 SourceDiagnosticRecordInstall.installStep mode fuel pins fe(DeclBasis kind)=
 expanded(Q.interpret B.Result(B.check[]kind)(SourceIndex.find fe)(SourceIndex.rawTable fe)).
Proof.
 intros Good Empty;change(output(SourceDiagnosticBasis.check(L.extend fe[])kind(CachedState.flushed CachedState.empty))=expanded(Q.interpret B.Result(B.check[]kind)(SourceIndex.find fe)(SourceIndex.rawTable fe))).
 rewrite(B.check_source fe[]kind(CachedState.flushed CachedState.empty)Good);apply output_finish;exact Empty.
Qed.
Theorem quotient mode fuel pins fe kind cv:SourceIndexBelow.Below fe->SourceIndex.environment fe=Env_empty->
 SourceDiagnosticRecordInstall.installStep mode fuel pins fe(DeclQuot kind cv)=
 expanded(Q.interpret B.Result(B.quotient[]kind cv)(SourceIndex.find fe)(SourceIndex.rawTable fe)).
Proof.
 intros Good Empty;change(output(SourceDiagnosticBasis.quotient(L.extend fe[])kind cv(CachedState.flushed CachedState.empty))=expanded(Q.interpret B.Result(B.quotient[]kind cv)(SourceIndex.find fe)(SourceIndex.rawTable fe))).
 rewrite(B.quotient_source fe[]kind cv(CachedState.flushed CachedState.empty)Good);apply output_finish;exact Empty.
Qed.
Theorem sound mode fuel pins fe cv:Name_eqb(cv_name cv)quotSoundName=true->SourceIndex.environment fe=Env_empty->
 SourceDiagnosticRecordInstall.installStep mode fuel pins fe(DeclAxiom cv)=
 expanded(Q.interpret B.Result(B.sound[]cv)(SourceIndex.find fe)(SourceIndex.rawTable fe)).
Proof.
 intros Named Empty;change(output(SourceDiagnosticAxiom.check(SourceDiagnosticExecutable.knot mode fe fuel)fe cv(CachedState.flushed CachedState.empty))=expanded(Q.interpret B.Result(B.sound[]cv)(SourceIndex.find fe)(SourceIndex.rawTable fe))).
 unfold SourceDiagnosticAxiom.check;rewrite Named.
 change(output(SourceDiagnosticBasis.sound(L.extend fe[])cv(CachedState.flushed CachedState.empty))=expanded(Q.interpret B.Result(B.sound[]cv)(SourceIndex.find fe)(SourceIndex.rawTable fe))).
 rewrite(B.sound_source fe[]cv(CachedState.flushed CachedState.empty));apply output_finish;exact Empty.
Qed.
Theorem inductive mode fuel pins fe block np kind:SourcePins.basisPinHit block=Some kind->
 SourceIndexBelow.Below fe->SourceIndex.environment fe=Env_empty->
 SourceDiagnosticRecordInstall.installStep mode fuel pins fe(DeclInd block np)=
 expanded(Q.interpret B.Result(B.check[]kind)(SourceIndex.find fe)(SourceIndex.rawTable fe)).
Proof.
 intros Pinned Good Empty;change(output(SourceDiagnosticImmediate.inductive(SourceDiagnosticExecutable.knot mode fe fuel)(SourceDiagnosticBlockTail.checkBlock mode fuel)fe block np(CachedState.flushed CachedState.empty))=expanded(Q.interpret B.Result(B.check[]kind)(SourceIndex.find fe)(SourceIndex.rawTable fe))).
 unfold SourceDiagnosticImmediate.inductive;rewrite Pinned.
 change(output(SourceDiagnosticBasis.check(L.extend fe[])kind(CachedState.flushed CachedState.empty))=expanded(Q.interpret B.Result(B.check[]kind)(SourceIndex.find fe)(SourceIndex.rawTable fe))).
 rewrite(B.check_source fe[]kind(CachedState.flushed CachedState.empty)Good);apply output_finish;exact Empty.
Qed.
Theorem source mode fuel pins fe d p:program d=Some p->SourceIndexBelow.Below fe->SourceIndex.environment fe=Env_empty->
 SourceDiagnosticRecordInstall.installStep mode fuel pins fe d=expanded(Q.interpret B.Result p(SourceIndex.find fe)(SourceIndex.rawTable fe)).
Proof.
 destruct d as[cv|cv val hint|cv val|cv val|kind|block np|kind cv];cbn[program];try discriminate.
 - destruct(Name_eqb(cv_name cv)quotSoundName)eqn:Named;[|discriminate].
   intros Selected Good Empty;inversion Selected;subst;apply sound;assumption.
 - intros Selected Good Empty;inversion Selected;subst;apply basis;assumption.
 - destruct(SourcePins.basisPinHit block)eqn:Pinned;[|discriminate].
   intros Selected Good Empty;inversion Selected;subst;eapply inductive;[exact Pinned|exact Good|exact Empty].
 - intros Selected Good Empty;inversion Selected;subst;apply quotient;assumption.
Qed.
End SourcePromiseBasisInstall.
Print Assumptions SourcePromiseBasisInstall.source.
