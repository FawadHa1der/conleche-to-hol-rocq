(** Executed former/constructor checks preserve the complete raw support
    invariant over arbitrary old families, before recursor installation. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax Semantics BlockParts BlockInstall BlockPositivity
  BlockInstallGeometry SourceGeneralPrefix SourceBasisPreservation SourceTablePresence
  SourceResolveStored SourceInstalledResolution SourceResolutionExtension SourceTemporaryResolve
  SourceConstructorStored TemporarySyntaxScopes.
Import ListNotations.
Unset Implicit Arguments.
Module SourceResolutionStages.
Import BlockInstallation BlockPositivity.
Module B:=InductiveBlocks.
Module R:=SourceInstalledResolution.
Module RS:=SourceResolveStored.
Module G:=SourceGeneralPrefix.
Theorem formers:forall ops env raw rec next cvs p,
  Name_nodup(B.memberNames raw)=true->checkBlockInds ops env raw rec=ret(next,(cvs,p))->
  SourceTablePresence.Holds env->R.Holds env->R.Holds next /\SourceTablePresence.Holds next.
Proof.
  intros ops env raw rec next cvs p unique accepted presence old.
  pose proof(G.retained _ _(proj1(BlockInstallGeometry.formers _ _ _ _ _ _ _ unique accepted)))as lookup.
  assert(tables:env_tables next=env_tables env).
  { rewrite(TemporarySyntaxScopes.output _ _ _ _ _ _ _ accepted);apply B.consBlockInds_tables. }
  split.
  - apply(R.extend env next lookup old).
    + exact(SourceTemporaryResolve.stored _ _ _ _ _ _ _ accepted(R.stored env old)).
    + intros name cv mi rp rules hf;left;rewrite(TemporarySyntaxScopes.output _ _ _ _ _ _ _ accepted)in hf.
      exact(TemporarySyntaxScopes.recursor_back cvs p rec 0 env name cv mi rp rules hf).
    + exact(SourceResolutionExtension.projection_back env next lookup tables presence).
  - exact(SourceResolutionExtension.presence env next lookup tables presence).
Qed.
Theorem constructors:forall ops env p members css sorts,
  Name_nodup(map(fun ca=>cv_name(fst ca))(concat css))=true->
  checkBlockCtors ops env env p members=ret(css,sorts)->SourceTablePresence.Holds env->R.Holds env->
  R.Holds(B.consBlockCtors(B.bs_nP p)css env) /\SourceTablePresence.Holds(B.consBlockCtors(B.bs_nP p)css env).
Proof.
  intros ops env p members css sorts unique accepted presence old.
  pose proof(G.retained _ _(proj1(BlockInstallGeometry.constructors _ _ _ _ _ _ _ unique accepted)))as lookup.
  pose proof(B.consBlockCtors_tables(B.bs_nP p)css env)as tables.
  split.
  - apply(R.extend env _ lookup old).
    + exact(SourceConstructorStored.checked _ _ _ _ _ _ _ accepted(R.stored env old)).
    + intros name cv mi rp rules hf;left;rewrite BlockInstallGeometry.constructors_install in hf.
      destruct(SourceBasisPreservation.installed_inv _ env name _ hf)as[hin|hold];[|exact hold].
      unfold BlockInstallGeometry.ctorInfos in hin;apply in_map_iff in hin as[[ctor nf][he hin]];discriminate.
    + exact(SourceResolutionExtension.projection_back env _ lookup tables presence).
  - exact(SourceResolutionExtension.presence env _ lookup tables presence).
Qed.
End SourceResolutionStages.
Print Assumptions SourceResolutionStages.constructors.
