(** Complete general inductive block installation through deferred
    queries. Every environment transition is a finite local addition;
    generated rules read the old constructor index before recursors are
    installed, and projection tables retain chronological push order. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck BlockTail
 SourceIndex SourceIndexBelow CachedBlockInstall CachedBlockTail SourceDiagnosticBlockTail SourceDiagnosticGeneration SourceDiagnosticState
 SourcePromiseState SourcePromiseMappedState SourcePromiseMappedBind SourcePromiseMappedRead SourcePromiseMappedOutput
 SourcePromiseLocalIndex SourcePromiseStateViews SourcePromiseBlockOps SourcePromiseBlockLists SourcePromiseThinBlockConstructors
 SourcePromiseThinBlockPass SourcePromiseThinGeneration SourcePromiseRecRecords SourcePromiseBlockTables ScanTypes.
Import ListNotations BlockInstallation UniformBlockInstall SourcePromiseBlockOps.
Unset Implicit Arguments.
Module SourcePromiseThinBlockInstall.
Module S:=SourcePromiseState.
Module SD:=SourceDiagnosticState.
Module M:=SourcePromiseMappedState.
Module L:=SourcePromiseLocalIndex.
Module B:=InductiveBlocks.
Local Opaque SourcePromiseThinGeneration.genRecCheck SourceDiagnosticGeneration.genRecCheck
 SourcePromiseThinBlockPass.check SourceDiagnosticBlockTail.checkBlockPass.
Definition Change:=(list ConstantInfo*list ProjTable)%type.
Definition realize fe(change:Change):=SourceIndex.pushTables(snd change)(L.extend fe(fst change)).
Definition entries(q:SourcePromiseThinBlockPass.Pass):=combine(B.bs_members(SourcePromiseThinBlockPass.passShape q))(combine(SourcePromiseThinBlockPass.passCtors q)(SourcePromiseThinBlockPass.passSorts q)).
Local Open Scope promise_block_scope.
Definition tail mode fuel block(q:SourcePromiseThinBlockPass.Pass):S.CheckCM Change:=
 let p:=SourcePromiseThinBlockPass.passShape q in
 SourcePromiseStateViews.pushed _ (SourcePromiseThinBlockPass.passAdded q)(SourcePromiseThinBlockConstructors.checkBlockIdxSorts(SourcePromiseBlockOps.shared mode fuel)p(combine(B.bs_members p)(SourcePromiseThinBlockPass.passFormers q)));;
 let added:=SourcePromiseBlockLists.blocks(B.bs_nP p)(SourcePromiseThinBlockPass.passCtors q)(SourcePromiseThinBlockPass.passAdded q)in
 S.flush;;SourcePromiseStateViews.pushed _ added(
 out<-SourcePromiseThinGeneration.genRecCheck mode fuel p(BlockPositivity.blockNestedBit p(SourcePromiseThinBlockPass.passKinds q))(SourcePromiseThinBlockPass.passParams q)(SourcePromiseThinBlockPass.passTable q)(SourcePromiseThinBlockPass.passReading q)(SourcePromiseThinBlockPass.passClasses q)(SourcePromiseThinBlockPass.passFormers q)block;;
 recs<-S.reads(SourcePromiseRecRecords.records p 0 out);;
 SourcePromiseStateViews.pushed _ (rev recs)(S.bind(SourcePromiseBlockTables.tables p(entries q))(fun tables=>S.ret(rev recs++added,tables)))).
Definition check mode fuel block(p0:B.BlockParts):S.CheckCM Change:=
 let p:=B.toBlockShape p0 in
 guard(Name_nodup(map(fun c=>cv_name(fst c))(B.allCtors p))&&Name_nodup(B.memberNames p))Invalid DuplicateName(ScanTypes.bytes("direct rec: duplicate constructor"%string));;
 S.flush;;q<-SourcePromiseThinBlockPass.check mode fuel p(B.blockRawRec p);;tail mode fuel block q.
Theorem tail_same mode fuel fe block q:SourceIndexBelow.Below fe->
 M.Mapped Change SourceIndex.Indexed fe(realize fe)(tail mode fuel block q)(SourceDiagnosticBlockTail.checkBlockTail mode fuel block(SourcePromiseThinBlockPass.realize fe q)).
Proof.
 intro Below;unfold tail,SourceDiagnosticBlockTail.checkBlockTail.
 cbn[SourcePromiseThinBlockPass.realize CachedBlockTail.passEnv CachedBlockTail.passShape CachedBlockTail.passFormers CachedBlockTail.passCtors CachedBlockTail.passSorts CachedBlockTail.passKinds CachedBlockTail.passParams CachedBlockTail.passTable CachedBlockTail.passReading CachedBlockTail.passClasses].
 apply M.bind_same.
 - apply SourcePromiseStateViews.pushed_same;[exact Below|apply SourcePromiseThinBlockConstructors.idxSorts_same;apply SourcePromiseBlockOps.shared_related].
 - intro;apply M.bind_same;[apply S.flush_same|intro].
   rewrite<-(SourcePromiseBlockLists.blocks_exact(B.bs_nP(SourcePromiseThinBlockPass.passShape q))(SourcePromiseThinBlockPass.passCtors q)(SourcePromiseThinBlockPass.passAdded q)fe).
   apply SourcePromiseStateViews.pushed_mapped;[exact Below|].
   apply M.bind_same;[apply SourcePromiseThinGeneration.same;apply L.below;exact Below|intro out].
   eapply(SourcePromiseMappedRead.exact (list ConstantInfo)Change SourceIndex.Indexed
     (L.extend fe(SourcePromiseBlockLists.blocks(B.bs_nP(SourcePromiseThinBlockPass.passShape q))(SourcePromiseThinBlockPass.passCtors q)(SourcePromiseThinBlockPass.passAdded q)))
     (realize fe)(SourcePromiseRecRecords.records(SourcePromiseThinBlockPass.passShape q)0 out) _ _
     (fun recs=>SourceDiagnosticBlockTail.checkBlockTables(SourcePromiseThinBlockPass.passShape q)(entries q)
       (CachedBlockTail.pushAll recs(L.extend fe(SourcePromiseBlockLists.blocks(B.bs_nP(SourcePromiseThinBlockPass.passShape q))(SourcePromiseThinBlockPass.passCtors q)(SourcePromiseThinBlockPass.passAdded q)))))).
   + apply SourcePromiseRecRecords.records_exact.
   + intro recs;apply SourcePromiseStateViews.pushed_mapped;[apply L.below;exact Below|].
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
 eapply SourcePromiseMappedBind.bind;[apply SourcePromiseThinBlockPass.same;exact Below|intro;apply tail_same;exact Below].
Qed.
End SourcePromiseThinBlockInstall.
