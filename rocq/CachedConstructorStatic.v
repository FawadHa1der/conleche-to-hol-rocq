(** Constructor insertion preserves the syntactic backing of the actual
    cached knot. The checks provide all stored scopes, and flushing moves
    the cache certificate to the newly installed environment. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockParts BlockInstall CoreReduction CoreKnot FormerCheckFacts InductiveStageScopes SourceDeclaration
  SourceScopes SourceFrame SourceIndex SourceProjectionFrames BlockProjectionScopes
  CachedState CachedInvariant CachedStoredFrames CachedIotaFrames CachedExecutable
  CachedBlockOps CachedBlockInstall CachedBlockQueries CachedBlockStatic CachedConstructorGroups.
Import ListNotations.
Unset Implicit Arguments.
Module CachedConstructorStatic.
Import BlockInstallation SourceFrame CachedState CachedInvariant.
Module B:=InductiveBlocks.
Module K:=CachedBlockInstall.
Lemma sum_rec_back:forall np cs env n cv mi rp rules,
  Env_find(B.consSumCtors np cs env)n=Some(CIRec cv mi rp rules)->
  Env_find env n=Some(CIRec cv mi rp rules).
Proof.
  intros np cs;induction cs as[|[a nf]cs ih];intros env n cv mi rp rules hr;[exact hr|].
  cbn[B.consSumCtors]in hr;apply ih in hr.
  change((if Name_eqb(cv_name a)n then Some(CICtor a np nf)else Env_find env n)=Some(CIRec cv mi rp rules))in hr.
  destruct(Name_eqb(cv_name a)n);[discriminate|exact hr].
Qed.
Lemma rec_back:forall np css env n cv mi rp rules,
  Env_find(B.consBlockCtors np css env)n=Some(CIRec cv mi rp rules)->
  Env_find env n=Some(CIRec cv mi rp rules).
Proof.
  intros np css;induction css;intros env n cv mi rp rules hr;[exact hr|].
  cbn[B.consBlockCtors]in hr;apply IHcss in hr;eapply sum_rec_back;exact hr.
Qed.
Theorem holds:forall ops env0 env p members css sorts,CachedBlockStatic.Holds env->
  checkBlockCtors ops env0 env p members=ret(css,sorts)->
  CachedBlockStatic.Holds(B.consBlockCtors(B.bs_nP p)css env).
Proof.
  intros ops env0 env p members css sorts hs hr;constructor.
  - eapply InductiveStageScopes.constructors;[exact(CachedBlockStatic.scopes env hs)|exact hr].
  - intros n cv mi rp rs hf;apply(CachedBlockStatic.rules env hs n cv mi rp rs);eapply rec_back;exact hf.
  - intros n cv mi rp rs hf;apply(CachedBlockStatic.rhs env hs n cv mi rp rs);eapply rec_back;exact hf.
  - apply(BlockProjectionScopes.same_tables env);[apply B.consBlockCtors_tables|exact(CachedBlockStatic.tables env hs)].
Qed.
Theorem transition:forall mode cachedFuel env0 env s p members css sorts out,
  CachedBlockStatic.Holds env->CSOK mode env s->Forall(fun q=>Frame 0(cv_type(snd q)))members->
  K.checkBlockCtors(CachedBlockOps.shared mode cachedFuel(SourceIndex.make env))
    (SourceIndex.make env0)(SourceIndex.make env)p members s=ret((css,sorts),out)->
  exists fuel,
    checkBlockCtors(CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel))env0 env p members=ret(css,sorts)/\
    CachedBlockStatic.Holds(B.consBlockCtors(B.bs_nP p)css env)/\
    CSOK mode(B.consBlockCtors(B.bs_nP p)css env)(flushed out).
Proof.
  intros mode cachedFuel env0 env s p members css sorts out hs hc hf hr.
  destruct(CachedConstructorGroups.block mode env0 env(CachedExecutable.knot mode(SourceIndex.make env)cachedFuel)
    (CachedBlockStatic.related env hs mode cachedFuel)members s p css sorts out hc hf hr)as[ho[f hp]].
  exists f;split;[exact hp|split].
  - eapply holds;eassumption.
  - exact(CachedInvariant.flush mode(B.consBlockCtors(B.bs_nP p)css env)mode env out ho).
Qed.
End CachedConstructorStatic.
Print Assumptions CachedConstructorStatic.transition.
