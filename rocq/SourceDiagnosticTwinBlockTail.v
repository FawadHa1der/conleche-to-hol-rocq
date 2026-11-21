(** Actual constructor, generated-recursion and projection-table tail.
    All output pushes are related to the original block-entry views. *)
From ConLeche Require Import Syntax SourceDiagnosticBlockTail SourceIndex SourceIndexTwin SourceIndexDelta SourcePushedFrom SourceBlockDeltas
 SourceStoredRulesTwin CachedBlockInstall CachedBlockTail SourceDiagnosticPointwise SourceDiagnosticRelRun SourceDiagnosticViewBlockOps
 SourceDiagnosticViewConstructorChecks SourceDiagnosticViewGeneratedRecursors SourceDiagnosticTwinBlockPass SourceDiagnosticTwinBlockTables.
Unset Implicit Arguments.
Module SourceDiagnosticTwinBlockTail.
Import CachedBlockTail.
Theorem pushes cs:forall fe,pushAll cs fe=SourceIndexDelta.pushAll cs fe.
Proof. induction cs;intro fe;[reflexivity|cbn[pushAll SourceIndexDelta.pushAll];apply IHcs]. Qed.
Theorem check mode fuel a b block x y:SourceIndexTwin.Twin a b->SourceDiagnosticTwinBlockPass.Related a b x y->
 SourceDiagnosticRelRun.Rel(SourcePushedFrom.Pushed a b)(SourceDiagnosticBlockTail.checkBlockTail mode fuel block x)(SourceDiagnosticBlockTail.checkBlockTail mode fuel block y).
Proof.
 intros Twin[Pushed Equal].
 destruct x as[fe1 cvs shape ctors sorts kinds normals params reading classes table],
 y as[fe2 cvs' shape' ctors' sorts' kinds' normals' params' reading' classes' table'];
 cbn[SourceDiagnosticTwinBlockPass.payload passEnv passFormers passShape passCtors passSorts passKinds passNormals
 passParams passReading passClasses passTable]in Equal,Pushed.
 injection Equal;intros;subst cvs' shape' ctors' sorts' kinds' normals' params' reading' classes' table'.
 pose proof(SourcePushedFrom.twin a b fe1 fe2 Twin Pushed)as Next.
 pose proof(SourceDiagnosticViewBlockOps.shared mode fuel fe1 fe2(SourceIndexTwin.find fe1 fe2 Next)(SourceIndexTwin.table fe1 fe2 Next))as Ops.
 unfold SourceDiagnosticBlockTail.checkBlockTail;cbn[passShape passEnv passFormers passCtors passSorts passKinds passNormals passParams passReading passClasses passTable].
 apply SourceDiagnosticRelRun.bind_same;[apply SourceDiagnosticViewConstructorChecks.indices;exact Ops|intro].
 set(c1:=CachedBlockInstall.consBlockCtors(BlockParts.InductiveBlocks.bs_nP shape)ctors fe1).
 set(c2:=CachedBlockInstall.consBlockCtors(BlockParts.InductiveBlocks.bs_nP shape)ctors fe2).
 assert(Ctors:SourcePushedFrom.Pushed fe1 fe2 c1 c2)by(apply SourceBlockDeltas.constructor_pushed).
 pose proof(SourcePushedFrom.twin fe1 fe2 c1 c2 Next Ctors)as CTwin.
 apply SourceDiagnosticRelRun.bind_same;[apply SourceDiagnosticPointwise.reflexive|intro].
 apply SourceDiagnosticRelRun.bind_same;[apply SourceDiagnosticViewGeneratedRecursors.check;exact CTwin|intro out].
 rewrite(SourceStoredRulesTwin.records _ _(SourceIndexTwin.find c1 c2 CTwin)).
 rewrite !pushes.
 set(recs:=blockRecInfos(SourceIndex.find c2)shape 0 out).
 assert(Recs:SourcePushedFrom.Pushed c1 c2(SourceIndexDelta.pushAll recs c1)(SourceIndexDelta.pushAll recs c2))by apply SourcePushedFrom.all.
 eapply SourceDiagnosticRelRun.weaken.
 - intros resultA resultB Tables;exact(SourcePushedFrom.transitive a b fe1 fe2 resultA resultB Pushed
   (SourcePushedFrom.transitive fe1 fe2 c1 c2 resultA resultB Ctors
   (SourcePushedFrom.transitive c1 c2 _ _ resultA resultB Recs Tables))).
 - apply SourceDiagnosticTwinBlockTables.tables;apply SourceIndexTwin.all;exact CTwin.
Qed.
End SourceDiagnosticTwinBlockTail.
Print Assumptions SourceDiagnosticTwinBlockTail.check.
