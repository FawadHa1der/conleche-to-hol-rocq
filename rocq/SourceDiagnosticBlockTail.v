(** The complete actual cached inductive block installer with rich source
    diagnostics. Every stage is concrete, including generated recursors,
    stored rule construction, table validation and all environment flushes. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck BlockTail
 SourceIndex CachedGuards CachedBlockInstall CachedBlockTail SourceDiagnosticState SourceDiagnosticBlockOps
 SourceDiagnosticBlockFormers SourceDiagnosticBlockConstructors SourceDiagnosticPositivity SourceDiagnosticRecTargets
 SourceDiagnosticGeneration ScanTypes.
Import ListNotations BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck UniformBlockInstall CachedBlockTail
 SourceDiagnosticBlockOps SourceDiagnosticBlockFormers SourceDiagnosticBlockConstructors SourceDiagnosticPositivity SourceDiagnosticRecTargets SourceDiagnosticGeneration.
Unset Implicit Arguments.
Module SourceDiagnosticBlockTail.
Module S:=SourceDiagnosticState.
Module O:=SourceDiagnosticBlockOps.
Module F:=SourceDiagnosticBlockFormers.
Module C:=SourceDiagnosticBlockConstructors.
Module P:=SourceDiagnosticPositivity.
Module T:=SourceDiagnosticRecTargets.
Module G:=SourceDiagnosticGeneration.
Module K:=CachedBlockTail.
Module B:=InductiveBlocks.
Definition text:=ScanTypes.bytes.
Local Open Scope diagnostic_block_scope.
Definition checkBlockPass mode fuel fe p isRec:S.CheckCM Pass:=
  ind<-checkBlockInds(shared mode fuel fe)fe p isRec;;
  let '(fe1,(cvs,p1)):=ind in
  S.flush;;
  let ops:=shared mode fuel fe1 in
  cs<-checkBlockCtors ops fe1 fe1 p1(combine(B.bs_members p1)cvs);;
  q<-blockNestCtx p1 cvs(SourceIndex.find fe1);;
  let '(ctx,holes):=q in
  cls<-checkBlockClasses ops fe1 p1(ctxParams ctx)(fst cs);;
  pos<-checkBlockPositivity ops fe1(SourceIndex.find fe1)p1 cvs(fst cs);;
  let '(kinds,(nfs,st)):=pos in
  st<-nestSeeds ops fe1 ctx(classSeeds ctx holes(snd cls))st;;
  ret(mkPass fe1 cvs p1(fst cs)(snd cs)kinds nfs(ctxParams ctx)(fst cls)(snd cls)(stateCtorNfs st)).
Definition checkStructProjTable t c lps np nf sort guards cv fe:S.CheckCM SourceIndex.Indexed:=
  bodies<-unwrap Internal CtorTelescope(text("direct structure: projection bodies"%string))(structProjBodies t np nf(cv_type cv));;
  guard((List.length bodies=?nf)&&forallb(fun b=>negb(hasFvar b)&&allLevelParamsDefined lps b&&
    CachedGuards.constsResolveFP fe b&&looseBVarsBounded(np+1)b)bodies)Internal LooseVariable(text("direct structure: projection body scoping"%string));;
  guard(isSome(SourceIndex.find fe t))Internal MissingContainer(text("direct structure: projection table before its structure"%string));;
  guard(negb(isSome(SourceIndex.findTable fe t)))Invalid DuplicateName(text("projection table taken"%string));;
  ret(SourceIndex.pushTable fe(mkProjTable t lps np c nf sort bodies guards)).
Fixpoint checkBlockTables p(entries:list(B.MemberShape*(list(ConstantVal*nat)*list(list Level))))fe:S.CheckCM SourceIndex.Indexed:=
  match entries with[]=>ret fe|(ms,(ctors,sortss))::rest=>
    fe'<-(match ctors,sortss with[(cv,nf)],[sorts]=>if B.ms_nIdx ms=?0 then
      checkStructProjTable(cv_name(B.ms_cvT ms))(cv_name cv)(B.blockLps p)(B.bs_nP p)nf(B.bs_resSort p)
        (structProjGuards(cv_type cv)(B.bs_nP p)nf sorts)cv fe
      else ret fe|_,_=>ret fe end);;checkBlockTables p rest fe' end.
Definition checkBlockTail mode fuel block(q:Pass):S.CheckCM SourceIndex.Indexed:=
  let p:=passShape q in let fe1:=passEnv q in
  checkBlockIdxSorts(shared mode fuel fe1)fe1 p(combine(B.bs_members p)(passFormers q));;
  let fe2:=CachedBlockInstall.CachedBlockInstall.consBlockCtors(B.bs_nP p)(passCtors q)fe1 in
  S.flush;;
  out<-genRecCheck mode fuel fe2 p(blockNestedBit p(passKinds q))(passParams q)
    (passTable q)(passReading q)(passClasses q)(passFormers q)block;;
  let recs:=K.blockRecInfos(SourceIndex.find fe2)p 0 out in
  checkBlockTables p(combine(B.bs_members p)(combine(passCtors q)(passSorts q)))(K.pushAll recs fe2).
Definition checkBlock mode fuel fe block(p0:B.BlockParts):S.CheckCM SourceIndex.Indexed:=
  let p:=B.toBlockShape p0 in
  guard(Name_nodup(map(fun c=>cv_name(fst c))(B.allCtors p))&&Name_nodup(B.memberNames p))Invalid DuplicateName(text("direct rec: duplicate constructor"%string));;
  S.flush;;
  q<-checkBlockPass mode fuel fe p(B.blockRawRec p);;checkBlockTail mode fuel block q.

Ltac step:=apply S.bind_refines;[|intro].
Theorem pass_refines mode fuel fe p isRec:S.Refines(checkBlockPass mode fuel fe p isRec)(K.checkBlockPass mode fuel fe p isRec).
Proof.
 unfold checkBlockPass,K.checkBlockPass.
 apply S.bind_refines;[apply F.inds_refine;apply O.shared_related|intros[fe1[cvs p1]]].
 step;[apply S.flush_refines|].
 step;[apply C.blockCtors_refine;apply O.shared_related|].
 apply S.bind_refines;[apply P.context_refines|intros[ctx holes]].
 step;[apply T.classes;apply O.shared_related|].
 apply S.bind_refines;[apply P.block;apply O.shared_related|intros[kinds[nfs st]]].
 step;[apply P.seeds;apply O.shared_related|apply O.ret_refines].
Qed.
Theorem table_refines t c lps np nf sort guards cv fe:
 S.Refines(checkStructProjTable t c lps np nf sort guards cv fe)(K.checkStructProjTable t c lps np nf sort guards cv fe).
Proof.
 unfold checkStructProjTable,K.checkStructProjTable;step;[apply O.unwrap_refines|].
 do 3(step;[apply O.guard_refines|]);apply O.ret_refines.
Qed.
Theorem tables_refine p entries:forall fe,S.Refines(checkBlockTables p entries fe)(K.checkBlockTables p entries fe).
Proof.
 induction entries as[|[ms[ctors sortss]]rest IH];intro fe;[apply O.ret_refines|].
 cbn[checkBlockTables K.checkBlockTables];apply S.bind_refines;[|intro;apply IH].
 destruct ctors as[|[cv nf][|c cs]],sortss as[|sorts[|us ss]];try apply O.ret_refines.
 destruct(B.ms_nIdx ms=?0);[apply table_refines|apply O.ret_refines].
Qed.
Theorem tail_refines mode fuel block q:S.Refines(checkBlockTail mode fuel block q)(K.checkBlockTail mode fuel block q).
Proof.
 unfold checkBlockTail,K.checkBlockTail.
 step;[apply C.idxSorts_refine;apply O.shared_related|].
 step;[apply S.flush_refines|].
 step;[apply G.refines|apply tables_refine].
Qed.
Theorem refines mode fuel fe block p:S.Refines(checkBlock mode fuel fe block p)(K.checkBlock mode fuel fe block p).
Proof.
 unfold checkBlock,K.checkBlock;step;[apply O.guard_refines|];step;[apply S.flush_refines|].
 step;[apply pass_refines|apply tail_refines].
Qed.
End SourceDiagnosticBlockTail.
Print Assumptions SourceDiagnosticBlockTail.pass_refines.
Print Assumptions SourceDiagnosticBlockTail.refines.
