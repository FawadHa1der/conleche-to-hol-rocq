(** Actual source weak-head normalization after former installation is
    deeply free of the newly introduced member names. Every installed
    syntax premise is inherited from the preceding environment. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax MemberNameSyntax BlockParts BlockInstall BlockPositivity CoreKnot
  SourceInstalledResolution SourceResolveStored SourceResolveNative SourceTablePresence
  SourceKnotNameFree FormerNameFreeInputs.
Unset Implicit Arguments.
Module FormerNameFreeWhnf.
Import BlockInstallation BlockPositivity.
Theorem checked:forall ops env0 env1 rawp p rec cvs ctx holes,
  checkBlockInds ops env0 rawp rec=ret(env1,(cvs,p))->
  blockNestCtx p cvs(Env_find env1)=ret(ctx,holes)->NoDup(ctxNames ctx)->
  SourceInstalledResolution.Holds env0->SourceTablePresence.Holds env0->SourceResolveNative.Installed env0->
  forall fuel mode d e nf,opWhnf(CoreKnot.opsAt mode fuel)env1 d e=ret nf->
  MemberNameSyntax.occDeep(ctxNames ctx)e=false->MemberNameSyntax.occDeep(ctxNames ctx)nf=false.
Proof.
  intros ops env0 env1 rawp p rec cvs ctx holes accepted context unique raw presence native fuel mode d e nf run free.
  pose proof(SourceResolveStored.types env0(SourceInstalledResolution.stored env0 raw))as types.
  pose proof(SourceResolveStored.values env0(SourceInstalledResolution.stored env0 raw))as values.
  pose proof(SourceResolveStored.rules env0(SourceInstalledResolution.stored env0 raw))as rules.
  pose proof(SourceInstalledResolution.heads env0 raw)as heads.
  pose proof(SourceInstalledResolution.projections env0 raw)as projections.
  eapply(SourceKnotNameFree.whnf env1(ctxNames ctx))with(fuel:=fuel)(mode:=mode)(d:=d)(e:=e).
  - eapply FormerNameFreeInputs.types;eassumption.
  - eapply FormerNameFreeInputs.values;eassumption.
  - eapply FormerNameFreeInputs.rules;eassumption.
  - eapply FormerNameFreeInputs.projections;eassumption.
  - eapply FormerNameFreeInputs.heads;eassumption.
  - eapply FormerNameFreeInputs.native;eassumption.
  - eapply FormerNameFreeInputs.constructors;eassumption.
  - eapply FormerNameFreeInputs.nat_names;eassumption.
  - eapply FormerNameFreeInputs.string_names;eassumption.
  - exact run.
  - exact free.
Qed.
End FormerNameFreeWhnf.
Print Assumptions FormerNameFreeWhnf.checked.
