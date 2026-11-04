(** Concrete Cached/CheckerC block driver. Core operations share a state
    within each environment. Formers, constructors and rule-less recursors
    introduce the source's explicit flushes. Stored recursor records are
    built from the constructors' index before any of them is pushed. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck BlockTail
  SourceIndex CachedState CachedGuards CachedDeclarationChecks CachedBlockOps CachedBlockInstall
  CachedBlockPositivity CachedBlockRecCheck.
Import ListNotations.
Unset Implicit Arguments.
Module CachedBlockTail.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck UniformBlockInstall
  CachedState CachedBlockOps CachedBlockInstall CachedBlockPositivity CachedBlockRecCheck.
Module B:=InductiveBlocks.
Local Open Scope cached_block_scope.
Record Pass:=mkPass{
  passEnv:SourceIndex.Indexed;passFormers:list ConstantVal;passShape:B.BlockShape;
  passCtors:list(list(ConstantVal*nat));passSorts:list(list(list Level));
  passKinds:list(list(list NestFieldKind));passNormals:list(list Expr);
  passParams:list Expr;passReading:ClassRead;passClasses:list TargetMajor;passTable:list NestCtorNf
}.
Definition checkBlockPass mode fuel fe p isRec:CheckCM Pass:=
  ind<-checkBlockInds(shared mode fuel fe)fe p isRec;;
  let '(fe1,(cvs,p1)):=ind in
  flushC;;
  let ops:=shared mode fuel fe1 in
  cs<-checkBlockCtors ops fe1 fe1 p1(combine(B.bs_members p1)cvs);;
  q<-blockNestCtx p1 cvs(SourceIndex.find fe1);;
  let '(ctx,holes):=q in
  cls<-checkBlockClasses ops fe1 p1(ctxParams ctx)(fst cs);;
  pos<-checkBlockPositivity ops fe1(SourceIndex.find fe1)p1 cvs(fst cs);;
  let '(kinds,(nfs,st)):=pos in
  st<-nestSeeds ops fe1 ctx(classSeeds ctx holes(snd cls))st;;
  ret(mkPass fe1 cvs p1(fst cs)(snd cs)kinds nfs(ctxParams ctx)(fst cls)(snd cls)(stateCtorNfs st)).
Fixpoint pushAll cs fe:=match cs with[]=>fe|ci::rest=>pushAll rest(SourceIndex.push fe ci)end.
Fixpoint blockRecInfos find p i out:=match out with
  |[]=>[]|(cv,(m,rhss))::rest=>CIRec cv(B.majorIdxAt p i)(B.rulePrefixAt p i)
    (tgtStoredRules find cv(B.rulePrefixAt p i)m rhss)::blockRecInfos find p(S i)rest end.
Definition checkStructProjTable t c lps np nf sort guards cv fe:CheckCM SourceIndex.Indexed:=
  bodies<-unwrap Internal CtorTelescope(structProjBodies t np nf(cv_type cv));;
  guard((length bodies=?nf)&&forallb(fun b=>negb(hasFvar b)&&allLevelParamsDefined lps b&&
    CachedGuards.constsResolveFP fe b&&looseBVarsBounded(np+1)b)bodies)Internal LooseVariable;;
  guard(isSome(SourceIndex.find fe t))Internal MissingContainer;;
  guard(negb(isSome(SourceIndex.findTable fe t)))Invalid DuplicateName;;
  ret(SourceIndex.pushTable fe(mkProjTable t lps np c nf sort bodies guards)).
Fixpoint checkBlockTables p(entries:list(B.MemberShape*(list(ConstantVal*nat)*list(list Level))))fe:CheckCM SourceIndex.Indexed:=
  match entries with[]=>ret fe|(ms,(ctors,sortss))::rest=>
    fe'<-(match ctors,sortss with[(cv,nf)],[sorts]=>if B.ms_nIdx ms=?0 then
      checkStructProjTable(cv_name(B.ms_cvT ms))(cv_name cv)(B.blockLps p)(B.bs_nP p)nf(B.bs_resSort p)
        (structProjGuards(cv_type cv)(B.bs_nP p)nf sorts)cv fe
      else ret fe|_,_=>ret fe end);;checkBlockTables p rest fe' end.
Definition checkBlockTail mode fuel block(q:Pass):CheckCM SourceIndex.Indexed:=
  let p:=passShape q in let fe1:=passEnv q in
  checkBlockIdxSorts(shared mode fuel fe1)fe1 p(combine(B.bs_members p)(passFormers q));;
  let fe2:=consBlockCtors(B.bs_nP p)(passCtors q)fe1 in
  flushC;;
  out<-genRecCheck(shadow mode fuel)fe2 p(blockNestedBit p(passKinds q))(passParams q)
    (passTable q)(passReading q)(passClasses q)(passFormers q)block;;
  let recs:=blockRecInfos(SourceIndex.find fe2)p 0 out in
  checkBlockTables p(combine(B.bs_members p)(combine(passCtors q)(passSorts q)))(pushAll recs fe2).
Definition checkBlock mode fuel fe block(p0:B.BlockParts):CheckCM SourceIndex.Indexed:=
  let p:=B.toBlockShape p0 in
  guard(Name_nodup(map(fun c=>cv_name(fst c))(B.allCtors p))&&Name_nodup(B.memberNames p))Invalid DuplicateName;;
  flushC;;
  q<-checkBlockPass mode fuel fe p(B.blockRawRec p);;checkBlockTail mode fuel block q.
Theorem recursors_make:forall find p out i env,
  pushAll(blockRecInfos find p i out)(SourceIndex.make env)=SourceIndex.make(consBlockRecsT find p i out env).
Proof.
  intros find p out;induction out as[|[cv[m rhss]]out ih];intros i env;[reflexivity|].
  cbn[blockRecInfos pushAll consBlockRecsT];rewrite SourceIndex.push_make;apply ih.
Qed.
Theorem run:forall mode fuel fe block p0 s fe' out,
  checkBlock mode fuel fe block p0 s=BlockInstallation.ret(fe',out)->
  Name_nodup(map(fun c=>cv_name(fst c))(B.allCtors(B.toBlockShape p0)))=true /\
  Name_nodup(B.memberNames(B.toBlockShape p0))=true /\
  exists q post,checkBlockPass mode fuel fe(B.toBlockShape p0)(B.blockRawRec(B.toBlockShape p0))(flushed s)=BlockInstallation.ret(q,post) /\
    checkBlockTail mode fuel block q post=BlockInstallation.ret(fe',out).
Proof.
  intros mode fuel fe block p0 s fe' out h;unfold checkBlock in h.
  apply CachedDeclarationChecks.bind_run in h as[[][post[hg h]]].
  apply CachedDeclarationChecks.lift_run in hg as[hg he];subst post.
  apply guard_ok in hg as[hg _];apply andb_true_iff in hg as[hc hm].
  change(bindC(checkBlockPass mode fuel fe(B.toBlockShape p0)(B.blockRawRec(B.toBlockShape p0)))
    (checkBlockTail mode fuel block)(flushed s)=BlockInstallation.ret(fe',out))in h.
  apply CachedDeclarationChecks.bind_run in h as[q[post[hq ht]]].
  repeat split;auto;exists q,post;auto.
Qed.
End CachedBlockTail.
Print Assumptions CachedBlockTail.recursors_make.
Print Assumptions CachedBlockTail.run.
