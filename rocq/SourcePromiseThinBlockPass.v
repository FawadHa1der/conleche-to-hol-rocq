(** Actual accepted block pass with a finite local addition list.
    Former checking determines the historical view for constructor,
    class and positivity checks; source contexts are reconstructed only
    in the correspondence theorem. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
 SourceIndex SourceIndexBelow CachedBlockTail SourceDiagnosticState SourceDiagnosticBlockOps SourceDiagnosticBlockTail
 SourceDiagnosticBlockConstructors SourceDiagnosticPositivity SourceDiagnosticRecTargets
 SourcePromiseState SourcePromiseMappedState SourcePromiseMappedBind SourcePromiseStateViews SourcePromiseLocalIndex
 SourcePromiseBlockOps SourcePromiseThinBlockFormers SourcePromiseThinBlockConstructors SourcePromiseBlockContext
 SourcePromiseBlockData SourcePromiseThinPositivity SourcePromiseRecTargets.
Import ListNotations BlockPositivity BlockRecursors GeneratedRecursorCheck SourcePromiseBlockOps.
Unset Implicit Arguments.
Module SourcePromiseThinBlockPass.
Module S:=SourcePromiseState.
Module SD:=SourceDiagnosticState.
Module M:=SourcePromiseMappedState.
Module B:=InductiveBlocks.
Module L:=SourcePromiseLocalIndex.
Record Pass:=mkPass{
 passAdded:list ConstantInfo;passFormers:list ConstantVal;passShape:B.BlockShape;
 passCtors:list(list(ConstantVal*nat));passSorts:list(list(list Level));
 passKinds:list(list(list NestFieldKind));passNormals:list(list Expr);
 passParams:list Expr;passReading:ClassRead;passClasses:list TargetMajor;passTable:list NestCtorNf}.
Definition realize fe(q:Pass):CachedBlockTail.Pass:=CachedBlockTail.mkPass(L.extend fe(passAdded q))(passFormers q)(passShape q)
 (passCtors q)(passSorts q)(passKinds q)(passNormals q)(passParams q)(passReading q)(passClasses q)(passTable q).
Local Open Scope promise_block_scope.
Definition body mode fuel added cvs p:S.CheckCM Pass:=
 S.flush;;let ops:=SourcePromiseBlockOps.shared mode fuel in
 cs<-SourcePromiseThinBlockConstructors.checkBlockCtors ops p(combine(B.bs_members p)cvs);;
 q<-SourcePromiseThinPositivity.blockNestCtx p cvs;;let '(ctx,holes):=q in
 cls<-SourcePromiseRecTargets.checkBlockClasses ops p(SourcePromiseBlockContext.ctxParams ctx)(fst cs);;
 pos<-SourcePromiseThinPositivity.checkBlockPositivity ops p cvs(fst cs);;let '(kinds,(nfs,st)):=pos in
 st<-SourcePromiseThinPositivity.nestSeeds ops ctx(SourcePromiseBlockContext.classSeeds ctx holes(snd cls))st;;
 ret(mkPass added cvs p(fst cs)(snd cs)kinds nfs(SourcePromiseBlockContext.ctxParams ctx)(fst cls)(snd cls)(stateCtorNfs st)).
Definition check mode fuel p isRec:S.CheckCM Pass:=
 ind<-SourcePromiseThinBlockFormers.checkBlockInds(SourcePromiseBlockOps.shared mode fuel)p isRec;;let '(added,(cvs,p1)):=ind in
 SourcePromiseStateViews.pushed _ added(body mode fuel added cvs p1).
Definition sourceBody mode fuel fe cvs p:SD.CheckCM CachedBlockTail.Pass:=SD.bind SD.flush(fun _=>
 let ops:=SourceDiagnosticBlockOps.shared mode fuel fe in
 SD.bind(SourceDiagnosticBlockConstructors.checkBlockCtors ops fe fe p(combine(B.bs_members p)cvs))(fun cs=>
 SD.bind(SourceDiagnosticPositivity.blockNestCtx p cvs(SourceIndex.find fe))(fun q=>let '(ctx,holes):=q in
 SD.bind(SourceDiagnosticRecTargets.checkBlockClasses ops fe p(ctxParams ctx)(fst cs))(fun cls=>
 SD.bind(SourceDiagnosticPositivity.checkBlockPositivity ops fe(SourceIndex.find fe)p cvs(fst cs))(fun pos=>
 let '(kinds,(nfs,st)):=pos in
 SD.bind(SourceDiagnosticPositivity.nestSeeds ops fe ctx(classSeeds ctx holes(snd cls))st)(fun st=>
 SD.ret(CachedBlockTail.mkPass fe cvs p(fst cs)(snd cs)kinds nfs(ctxParams ctx)(fst cls)(snd cls)(stateCtorNfs st)))))))).
Theorem body_same original added mode fuel cvs p:
 M.Mapped Pass CachedBlockTail.Pass(L.extend original added)(realize original)(body mode fuel added cvs p)
 (sourceBody mode fuel(L.extend original added)cvs p).
Proof.
 unfold body,sourceBody.
 apply M.bind_same;[apply S.flush_same|intro].
 apply M.bind_same;[apply SourcePromiseThinBlockConstructors.blockCtors_same;apply SourcePromiseBlockOps.shared_related|intro cs].
 eapply SourcePromiseMappedBind.bind;[apply SourcePromiseThinPositivity.context_same|intros[ctx holes]].
 cbn[SourcePromiseBlockData.interpreted fst snd].
 apply M.bind_same;[apply SourcePromiseRecTargets.classes;apply SourcePromiseBlockOps.shared_related|intro cls].
 apply M.bind_same;[apply SourcePromiseThinPositivity.block;apply SourcePromiseBlockOps.shared_related|intros[kinds[nfs st]]].
 rewrite SourcePromiseBlockContext.seeds_exact.
 apply M.bind_same;[apply SourcePromiseThinPositivity.seeds;apply SourcePromiseBlockOps.shared_related|intro later].
 intro cache;reflexivity.
Qed.
Theorem same mode fuel fe p isRec:SourceIndexBelow.Below fe->
 M.Mapped Pass CachedBlockTail.Pass fe(realize fe)(check mode fuel p isRec)
 (SourceDiagnosticBlockTail.checkBlockPass mode fuel fe p isRec).
Proof.
 intro Below;unfold check,SourceDiagnosticBlockTail.checkBlockPass.
 eapply SourcePromiseMappedBind.bind;[apply SourcePromiseThinBlockFormers.inds_same;apply SourcePromiseBlockOps.shared_related|intros[added[cvs p1]]].
 cbn[SourcePromiseThinBlockFormers.installed fst snd].
 apply SourcePromiseStateViews.pushed_mapped;[exact Below|apply body_same].
Qed.
End SourcePromiseThinBlockPass.
