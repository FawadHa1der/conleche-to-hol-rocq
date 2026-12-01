(** Complete general inductive block installation through deferred
    queries. Every environment transition is a finite local addition;
    generated rules read the old constructor index before recursors are
    installed, and projection tables retain chronological push order. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck BlockTail
 SourceIndex SourceIndexBelow CachedBlockInstall CachedBlockTail SourceDiagnosticBlockTail SourceDiagnosticGeneration SourceDiagnosticState
 SourcePromiseState SourcePromiseMappedState SourcePromiseMappedBind SourcePromiseMappedRead SourcePromiseMappedOutput
 SourcePromiseLocalIndex SourcePromiseStateViews SourcePromiseBlockOps SourcePromiseBlockLists SourcePromiseBlockConstructors
 SourcePromiseBlockPass SourcePromiseGeneration SourcePromiseRecRecords SourcePromiseBlockTables ScanTypes.
Import ListNotations BlockInstallation UniformBlockInstall SourcePromiseBlockOps.
Unset Implicit Arguments.
Module SourcePromiseBlockInstall.
Module S:=SourcePromiseState.
Module SD:=SourceDiagnosticState.
Module M:=SourcePromiseMappedState.
Module L:=SourcePromiseLocalIndex.
Module V:=SourcePromiseStateViews.
Module B:=InductiveBlocks.
Local Opaque SourcePromiseGeneration.genRecCheck SourceDiagnosticGeneration.genRecCheck
 SourcePromiseBlockPass.check SourceDiagnosticBlockTail.checkBlockPass.
Definition Change:=(list ConstantInfo*list ProjTable)%type.
Definition realize fe(change:Change):=SourceIndex.pushTables(snd change)(L.extend fe(fst change)).
Definition entries(q:SourcePromiseBlockPass.Pass):=combine(B.bs_members(SourcePromiseBlockPass.passShape q))(combine(SourcePromiseBlockPass.passCtors q)(SourcePromiseBlockPass.passSorts q)).
Local Open Scope promise_block_scope.
Definition tail mode fuel block(q:SourcePromiseBlockPass.Pass):S.CheckCM Change:=
 let p:=SourcePromiseBlockPass.passShape q in
 V.pushed _ (SourcePromiseBlockPass.passAdded q)(SourcePromiseBlockConstructors.checkBlockIdxSorts(SourcePromiseBlockOps.shared mode fuel)p(combine(B.bs_members p)(SourcePromiseBlockPass.passFormers q)));;
 let added:=SourcePromiseBlockLists.blocks(B.bs_nP p)(SourcePromiseBlockPass.passCtors q)(SourcePromiseBlockPass.passAdded q)in
 S.flush;;V.pushed _ added(
 out<-SourcePromiseGeneration.genRecCheck mode fuel p(BlockPositivity.blockNestedBit p(SourcePromiseBlockPass.passKinds q))(SourcePromiseBlockPass.passParams q)(SourcePromiseBlockPass.passTable q)(SourcePromiseBlockPass.passReading q)(SourcePromiseBlockPass.passClasses q)(SourcePromiseBlockPass.passFormers q)block;;
 recs<-S.reads(SourcePromiseRecRecords.records p 0 out);;
 V.pushed _ (rev recs)(S.bind(SourcePromiseBlockTables.tables p(entries q))(fun tables=>S.ret(rev recs++added,tables)))).
Definition check mode fuel block(p0:B.BlockParts):S.CheckCM Change:=
 let p:=B.toBlockShape p0 in
 guard(Name_nodup(map(fun c=>cv_name(fst c))(B.allCtors p))&&Name_nodup(B.memberNames p))Invalid DuplicateName(ScanTypes.bytes("direct rec: duplicate constructor"%string));;
 S.flush;;q<-SourcePromiseBlockPass.check mode fuel p(B.blockRawRec p);;tail mode fuel block q.
Theorem tail_same mode fuel fe block q:SourceIndexBelow.Below fe->
 M.Mapped Change SourceIndex.Indexed fe(realize fe)(tail mode fuel block q)(SourceDiagnosticBlockTail.checkBlockTail mode fuel block(SourcePromiseBlockPass.realize fe q)).
Proof.
 intro Below;unfold tail,SourceDiagnosticBlockTail.checkBlockTail.
 cbn[SourcePromiseBlockPass.realize CachedBlockTail.passEnv CachedBlockTail.passShape CachedBlockTail.passFormers CachedBlockTail.passCtors CachedBlockTail.passSorts CachedBlockTail.passKinds CachedBlockTail.passParams CachedBlockTail.passTable CachedBlockTail.passReading CachedBlockTail.passClasses].
 apply M.bind_same.
 - apply V.pushed_same;[exact Below|apply SourcePromiseBlockConstructors.idxSorts_same;apply SourcePromiseBlockOps.shared_related].
 - intro;apply M.bind_same;[apply S.flush_same|intro].
   rewrite<-(SourcePromiseBlockLists.blocks_exact(B.bs_nP(SourcePromiseBlockPass.passShape q))(SourcePromiseBlockPass.passCtors q)(SourcePromiseBlockPass.passAdded q)fe).
   apply V.pushed_mapped;[exact Below|].
   apply M.bind_same;[apply SourcePromiseGeneration.same;apply L.below;exact Below|intro out].
   eapply(SourcePromiseMappedRead.exact (list ConstantInfo)Change SourceIndex.Indexed
     (L.extend fe(SourcePromiseBlockLists.blocks(B.bs_nP(SourcePromiseBlockPass.passShape q))(SourcePromiseBlockPass.passCtors q)(SourcePromiseBlockPass.passAdded q)))
     (realize fe)(SourcePromiseRecRecords.records(SourcePromiseBlockPass.passShape q)0 out) _ _
     (fun recs=>SourceDiagnosticBlockTail.checkBlockTables(SourcePromiseBlockPass.passShape q)(entries q)
       (CachedBlockTail.pushAll recs(L.extend fe(SourcePromiseBlockLists.blocks(B.bs_nP(SourcePromiseBlockPass.passShape q))(SourcePromiseBlockPass.passCtors q)(SourcePromiseBlockPass.passAdded q)))))).
   + apply SourcePromiseRecRecords.records_exact.
   + intro recs;apply V.pushed_mapped;[apply L.below;exact Below|].
     apply SourcePromiseMappedOutput.map.
     unfold realize;cbn[fst snd];rewrite SourcePromiseRecRecords.extend_app,SourcePromiseRecRecords.pushed_exact.
     apply SourcePromiseBlockTables.tables_same.
Qed.
Theorem same mode fuel fe block p:SourceIndexBelow.Below fe->
 M.Mapped Change SourceIndex.Indexed fe(realize fe)(check mode fuel block p)(SourceDiagnosticBlockTail.checkBlock mode fuel fe block p).
Proof.
 intro Below;unfold check,SourceDiagnosticBlockTail.checkBlock.
 apply M.bind_same;[apply SourcePromiseBlockOps.guard_same|intro].
 apply M.bind_same;[apply S.flush_same|intro].
 eapply SourcePromiseMappedBind.bind;[apply SourcePromiseBlockPass.same;exact Below|intro;apply tail_same;exact Below].
Qed.
End SourcePromiseBlockInstall.
Print Assumptions SourcePromiseBlockInstall.same.
