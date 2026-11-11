(** External stored families in an in-progress block. This transports
    the previously constructed foundation through actual former
    installation without demanding a completed model of the new block. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockInstall BlockPositivity StoredLfpDatum StoredContainerCoverage StoredFormerSignature
  StoredFormerSyntax StoredConstructorReading StoredCtorCoverage StoredSignatureCoverage
  StoredPresentationVisibility SourceModelExtension SourceStoredFoundation SourceSignedFoundation
  FormerOutsideLookup FormerLookupFacts StoredFormerContext StoredFormerLevels StoredLevelSyntax.
Unset Implicit Arguments.
Module SourceSignedContext.
Import BlockInstallation BlockPositivity.
Section Context.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Record Holds(env:Env)(cval:Name->(Name->nat)->V)(ctx:NestCtx):Type:={
  recorded:StoredPresentationVisibility.Recorded C M H env cval;
  coverage:StoredContainerCoverage.Cover env ctx
    (StoredContainerCoverage.blocks C M H cval(StoredPresentationVisibility.presentations C M H env cval recorded));
  signatures:StoredSignatureCoverage.Holds C M H
    (StoredContainerCoverage.blocks C M H cval(StoredPresentationVisibility.presentations C M H env cval recorded))cval;
  syntax:StoredFormerSyntax.Coverage env cval
    (StoredContainerCoverage.blocks C M H cval(StoredPresentationVisibility.presentations C M H env cval recorded));
  readings:StoredCtorCoverage.Holds C M H env
    (StoredContainerCoverage.blocks C M H cval(StoredPresentationVisibility.presentations C M H env cval recorded));
  levels:StoredFormerLevels.Coverage env cval
    (StoredContainerCoverage.blocks C M H cval(StoredPresentationVisibility.presentations C M H env cval recorded));
  widths:forall datum,In datum(StoredContainerCoverage.blocks C M H cval
    (StoredPresentationVisibility.presentations C M H env cval recorded))->
    StoredLfpDatum.width datum=StoredLfpDatum.members datum;
  level_syntax:forall datum,In datum(StoredContainerCoverage.blocks C M H cval
    (StoredPresentationVisibility.presentations C M H env cval recorded))->StoredLevelSyntax.Holds datum
}.
Definition former:forall env model,SourceSignedFoundation.State C M H env model->
  forall ops raw isRec next cvs p ctx holes nextval,
  checkBlockInds ops env raw isRec=ret(next,(cvs,p))->
  blockNestCtx p cvs(Env_find next)=ret(ctx,holes)->
  SourceModelExtension.Holds env(em_cval model)next nextval->Holds next nextval ctx.
Proof.
  intros env model state ops raw isRec next cvs p ctx holes nextval accepted context growth.
  pose(old:=SourceSignedFoundation.stored C M H env model state).
  pose(prior:=SourceStoredFoundation.stored C M H env model old).
  refine({|recorded:=StoredPresentationVisibility.transport C M H env next(em_cval model)nextval growth prior|}).
  - change(StoredContainerCoverage.Cover next ctx(SourceStoredFoundation.blocks C M H env model old)).
    apply(StoredFormerContext.cover V env next ctx _ (SourceModelExtension.lookup _ _ _ _ growth)
      (SourceStoredFoundation.constructor_names C M H env model old)
      (SourceStoredFoundation.families C M H env model old)
      (SourceStoredFoundation.metadata C M H env model old)).
    + intro n;rewrite(FormerLookupFacts.context_find _ _ _ _ _ context);reflexivity.
    + exact(FormerOutsideLookup.checked _ _ _ _ _ _ _ _ _ accepted context).
  - change(StoredSignatureCoverage.Holds C M H(SourceStoredFoundation.blocks C M H env model old)nextval).
    eapply StoredSignatureCoverage.extension;[exact growth| |exact(SourceSignedFoundation.signatures C M H env model state)].
    intros datum member;exact(StoredPresentationVisibility.visible C M H env(em_cval model)prior datum member).
  - change(StoredFormerSyntax.Coverage next nextval(SourceStoredFoundation.blocks C M H env model old)).
    exact(StoredFormerSyntax.coverage_extension _ _ _ _ _ growth(SourceSignedFoundation.former_syntax C M H env model state)).
  - change(StoredCtorCoverage.Holds C M H next(SourceStoredFoundation.blocks C M H env model old)).
    exact(StoredCtorCoverage.extension C M H env next(SourceModelExtension.lookup _ _ _ _ growth)_
      (SourceSignedFoundation.constructor_readings C M H env model state)).
  - change(StoredFormerLevels.Coverage next nextval(SourceStoredFoundation.blocks C M H env model old)).
    exact(StoredFormerLevels.coverage_extension _ _ _ _ _ growth(SourceSignedFoundation.former_levels C M H env model state)).
  - exact(SourceStoredFoundation.widths C M H env model old).
  - exact(SourceStoredFoundation.level_syntax C M H env model old).
Defined.
End Context.
End SourceSignedContext.
Print Assumptions SourceSignedContext.former.
