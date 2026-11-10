(** Complete raw-resolution state after actual generated recursor storage.
    Stored eta flags themselves certify the constructor/former links, for
    both ordinary and auxiliary nested classes. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax Semantics BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  ResolvedReading SourceGeneralPrefix BlockRecursorGeometry BlockProjectionScopes SourceBasisPreservation
  SourceResolveSyntax SourceResolveStored SourceResolveMajor SourceInstalledResolution SourceResolutionExtension
  SourceGeneratedResolution SourceTablePresence StoredEtaLinks.
Import ListNotations.
Unset Implicit Arguments.
Module SourceResolutionRecursors.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck.
Module B:=InductiveBlocks.
Module R:=SourceInstalledResolution.
Module RS:=SourceResolveStored.
Definition Info env ci:=match ci with
  | CIRec cv mi rp rules=>
    (forall rule,In rule rules->rr_eta rule=true->exists ctor np nf,Env_find env(rr_ctor rule)=Some(CICtor ctor np nf)) /\
    SourceResolveMajor.Heads env rules
  | _=>True end.
Lemma infos:forall entries find p i final,(forall n ci,find n=Some ci->Env_find final n=Some ci)->
  Forall(Info final)(BlockRecursorGeometry.infos find p i entries).
Proof.
  induction entries as[|[cv[major rhss]]rest ih];intros find p i final keep;[constructor|].
  cbn[BlockRecursorGeometry.infos];constructor.
  - split.
    + exact(StoredEtaLinks.constructor find final keep cv(B.rulePrefixAt p i)major rhss).
    + exact(StoredEtaLinks.heads find final keep cv(B.rulePrefixAt p i)major rhss).
  - exact(ih find p(S i)final keep).
Qed.
Theorem installed:forall ops env p nested params table rd initial cvs block out,
  genRecCheck ops env p nested params table rd initial cvs block=ret out->
  SourceTablePresence.Holds env->R.Holds env->R.Holds(consBlockRecsT(Env_find env)p 0 out env).
Proof.
  intros ops env p nested params table rd initial cvs block out accepted presence old.
  set(final:=consBlockRecsT(Env_find env)p 0 out env).
  pose proof(proj1(BlockRecursorGeometry.generated _ _ _ _ _ _ _ _ _ _ _ accepted))as hg.
  assert(lookup:ResolvedReading.LookupExt env final)by(exact(SourceGeneralPrefix.retained _ _ hg)).
  assert(names:RS.Names env final)by(intros n hn;exact(ResolvedReading.resolved_extend env final lookup n hn)).
  assert(info:forall name cv mi rp rules,Env_find final name=Some(CIRec cv mi rp rules)->Info final(CIRec cv mi rp rules)).
  { intros name cv mi rp rules hf;unfold final in hf;rewrite BlockRecursorGeometry.installed in hf.
    destruct(SourceBasisPreservation.installed_inv _ env name _ hf)as[hin|hold].
    - exact(proj1(Forall_forall _ _)(infos out(Env_find env)p 0 final lookup)_ hin).
    - split.
      + intros rule hin heta;destruct(R.eta_constructors env old name cv mi rp rules hold rule hin heta)as[ctor[np[nf hc]]].
        exists ctor,np,nf;exact(lookup _ _ hc).
      + exact(SourceResolutionExtension.old_heads env final lookup old name cv mi rp rules hold). }
  constructor.
  - exact(SourceGeneratedResolution.installed _ _ _ _ _ _ _ _ _ _ _ accepted(R.stored env old)).
  - intros name cv mi rp rules hf;exact(proj1(info name cv mi rp rules hf)).
  - intros name cv mi rp rules hf;exact(proj2(info name cv mi rp rules hf)).
  - intros n i entry hf;apply(RS.expression env final names).
    apply(R.projections env old n i entry).
    exact(SourceResolutionExtension.projection_back env final lookup(BlockProjectionScopes.recursor_tables out(Env_find env)p 0 env)
      presence n i entry hf).
Qed.
End SourceResolutionRecursors.
Print Assumptions SourceResolutionRecursors.installed.
