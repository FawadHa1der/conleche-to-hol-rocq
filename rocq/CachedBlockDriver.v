(** The cached phase driver factored over the source ShadowOps record.
    Its concrete specialization is definitionally the installed driver. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck BlockTail
  SourceIndex CachedState CachedBlockOps CachedBlockInstall CachedBlockPositivity CachedBlockRecCheck CachedBlockTail.
Import ListNotations.
Unset Implicit Arguments.
Module CachedBlockDriver.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck UniformBlockInstall
  CachedState CachedBlockOps CachedBlockInstall CachedBlockPositivity CachedBlockRecCheck CachedBlockTail.
Module B:=InductiveBlocks.
Local Open Scope cached_block_scope.
Definition pass so fe p isRec:CheckCM Pass:=
  ind<-checkBlockInds(opsAt so fe)fe p isRec;;
  let '(fe1,(cvs,p1)):=ind in
  flush so;;
  let ops:=opsAt so fe1 in
  cs<-checkBlockCtors ops fe1 fe1 p1(combine(B.bs_members p1)cvs);;
  q<-blockNestCtx p1 cvs(SourceIndex.find fe1);;
  let '(ctx,holes):=q in
  cls<-checkBlockClasses ops fe1 p1(ctxParams ctx)(fst cs);;
  pos<-checkBlockPositivity ops fe1(SourceIndex.find fe1)p1 cvs(fst cs);;
  let '(kinds,(nfs,st)):=pos in
  st<-nestSeeds ops fe1 ctx(classSeeds ctx holes(snd cls))st;;
  ret(mkPass fe1 cvs p1(fst cs)(snd cs)kinds nfs(ctxParams ctx)(fst cls)(snd cls)(stateCtorNfs st)).
Definition tail so block(q:Pass):CheckCM SourceIndex.Indexed:=
  let p:=passShape q in let fe1:=passEnv q in
  checkBlockIdxSorts(opsAt so fe1)fe1 p(combine(B.bs_members p)(passFormers q));;
  let fe2:=consBlockCtors(B.bs_nP p)(passCtors q)fe1 in
  flush so;;
  out<-genRecCheck(so)fe2 p(blockNestedBit p(passKinds q))(passParams q)
    (passTable q)(passReading q)(passClasses q)(passFormers q)block;;
  let recs:=blockRecInfos(SourceIndex.find fe2)p 0 out in
  checkBlockTables p(combine(B.bs_members p)(combine(passCtors q)(passSorts q)))(pushAll recs fe2).
Definition check so fe block(p0:B.BlockParts):CheckCM SourceIndex.Indexed:=
  let p:=B.toBlockShape p0 in
  guard(Name_nodup(map(fun c=>cv_name(fst c))(B.allCtors p))&&Name_nodup(B.memberNames p))Invalid DuplicateName;;
  flush so;;
  q<-pass so fe p(B.blockRawRec p);;tail so block q.
Theorem pass_actual:forall mode fuel fe p rec,
  pass(shadow mode fuel)fe p rec=CachedBlockTail.checkBlockPass mode fuel fe p rec.
Proof. reflexivity. Qed.
Theorem tail_actual:forall mode fuel block q,
  tail(shadow mode fuel)block q=CachedBlockTail.checkBlockTail mode fuel block q.
Proof. reflexivity. Qed.
Theorem actual:forall mode fuel fe block p,
  check(shadow mode fuel)fe block p=CachedBlockTail.checkBlock mode fuel fe block p.
Proof. reflexivity. Qed.
End CachedBlockDriver.
Print Assumptions CachedBlockDriver.actual.
