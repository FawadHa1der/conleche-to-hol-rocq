(** Closed syntactic reading-support bridge for actual pure source nested
    constructor passes. All callback properties come from the executed
    source knot and preceding installed syntax invariants. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity CoreKnot FormerCheckFacts
  SourceInstalledResolution SourceResolveStored SourceResolveNative SourceTablePresence CachedBlockStatic
  FormerSyntaxServices SourceLiteralInputs NestedAcceptedSupport NestedRootData NestedSemanticData
  NestedConstructorOutputs ReadNameSupport.
Unset Implicit Arguments.
Module SourceNestedSupport.
Import BlockInstallation BlockPositivity.
Theorem checked:forall mode fuel env0 env1 np decl rawp p rec cvs ctx holes ids ctors sorts data,
  InductiveBlocks.blockShape np decl=Some rawp->
  checkBlockInds(CoreKnot.opsAt mode fuel)env0 rawp rec=ret(env1,(cvs,p))->
  blockNestCtx p cvs(Env_find env1)=ret(ctx,holes)->NoDup(ctxNames ctx)->
  SourceInstalledResolution.Holds env0->SourceTablePresence.Holds env0->SourceResolveNative.Installed env0->CachedBlockStatic.Holds env0->
  (forall m cv,nth_error cvs m=Some cv->ids m=FormerCheckFacts.indices(ctxNumParams ctx)cv)->
  checkBlockCtors(CoreKnot.opsAt mode fuel)env1 env1 p(combine(InductiveBlocks.bs_members p)cvs)=ret(ctors,sorts)->
  Forall2(Forall2(NestedRootData.Matches(CoreKnot.opsAt mode fuel)env1 ctx holes))ctors data->
  nestUniform ctx ctors=ret tt->
  checkAbsCtorSortsAll(CoreKnot.opsAt mode fuel)env1 ctx ctors(map(map(NestedConstructorOutputs.output ctx))data)=ret tt->
  forall m cv,nth_error cvs m=Some cv->
  ReadNameSupport.Support env0 ctx ids(NestedSemanticData.table data)(FormerCheckFacts.parameters(ctxNumParams ctx)cv).
Proof.
  intros mode fuel env0 env1 np decl rawp p rec cvs ctx holes ids ctors sorts data shape accepted context unique raw presence native static
    index_fields groups alignment uniform absolute m cv selected.
  eapply NestedAcceptedSupport.support with(ops:=CoreKnot.opsAt mode fuel)(env1:=env1)(np:=np)(decl:=decl)(rawp:=rawp)(p:=p)(rec:=rec)
    (cvs:=cvs)(holes:=holes)(ctors:=ctors)(sorts:=sorts);try eassumption.
  - exact(SourceResolveStored.types env0(SourceInstalledResolution.stored env0 raw)).
  - exact(FormerSyntaxServices.resolves _ _ _ _ _ _ _ accepted raw presence native fuel mode).
  - exact(FormerSyntaxServices.names_free _ _ _ _ _ _ _ _ _ accepted context unique raw presence native fuel mode).
  - exact(FormerSyntaxServices.frames _ _ _ _ _ _ _ accepted static fuel mode).
  - exact(SourceLiteralInputs.full fuel mode env1).
Qed.
End SourceNestedSupport.
Print Assumptions SourceNestedSupport.checked.
