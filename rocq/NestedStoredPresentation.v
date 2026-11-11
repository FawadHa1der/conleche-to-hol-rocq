(** The complete reusable presentation of the actual accepted nested
    family, in the exact constructor-stage model. All components are
    constructed from source acceptance. The extension theorem preserves
    this identical datum when recursors and tables are installed later. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockTail CoreKnot HoleAcc SourceModelExtension
  SourceSignedFoundation SourceStoredFoundation SourceFoundation SourceInstalledInvariant
  NestedConstructorConstruction NestedStoredDatum NestedStoredClause NestedStoredMetadata
  NestedStoredSignature NestedStoredSyntax NestedStoredCtorReading NestedStoredLevels NestedStoredLevelSyntax
  StoredLfpDatum StoredContainerCoverage StoredContainerGrowth StoredCoverageTransport
  StoredPresentationVisibility StoredFormerSignature StoredFormerSyntax StoredConstructorReading
  StoredFormerLevels StoredLevelSyntax.
Import ListNotations.
Unset Implicit Arguments.
Module NestedStoredPresentation.
Import BlockInstallation BlockPositivity UniformBlockInstall.
Section Presentation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Record Built(env:Env)(cval:Name->(Name->nat)->V)(datum:StoredLfpDatum.Data V):Prop:={
  names_length:length(StoredLfpDatum.names datum)=StoredLfpDatum.members datum;
  width:StoredLfpDatum.width datum=StoredLfpDatum.members datum;
  clause:StoredLfpDatum.Clause C M H datum cval;
  visible:StoredPresentationVisibility.Visible env datum;
  metadata:forall target,(forall n,ctxFind target n=Env_find env n)->StoredContainerCoverage.BlockOk env target datum;
  signature:StoredFormerSignature.Holds C M H datum cval;
  syntax:StoredFormerSyntax.Holds env cval datum;
  constructors:StoredConstructorReading.Holds C M H datum env;
  levels:StoredFormerLevels.Holds env cval datum;
  level_syntax:StoredLevelSyntax.Holds datum
}.
Definition recorded:forall env cval datum,Built env cval datum->StoredPresentationVisibility.Recorded C M H env cval.
Proof.
  intros env cval datum built;exact(StoredPresentationVisibility.cons C M H env cval datum
    (names_length _ _ _ built)(clause _ _ _ built)(visible _ _ _ built)
    (StoredPresentationVisibility.empty C M H env cval)).
Defined.
Theorem extension:forall env cval next nextval datum,
  SourceModelExtension.Holds env cval next nextval->StoredContainerGrowth.ConstructorNames env->
  Built env cval datum->Built next nextval datum.
Proof.
  intros env cval next nextval datum growth names built;constructor.
  - exact(names_length _ _ _ built).
  - exact(width _ _ _ built).
  - exact(StoredPresentationVisibility.transport_clause C M H env next cval nextval growth datum
      (visible _ _ _ built)(clause _ _ _ built)).
  - exact(StoredPresentationVisibility.transport_visible env next cval nextval growth datum(visible _ _ _ built)).
  - intros target find;exact(StoredContainerGrowth.block env next(StoredCoverageTransport.context env)target
      (SourceModelExtension.lookup _ _ _ _ growth)(fun _=>eq_refl)find names V datum
      (metadata _ _ _ built(StoredCoverageTransport.context env)(fun _=>eq_refl))).
  - exact(StoredFormerSignature.extension C M H env cval next nextval datum growth
      (proj1(visible _ _ _ built))(signature _ _ _ built)).
  - exact(StoredFormerSyntax.extension _ _ _ _ _ growth(syntax _ _ _ built)).
  - exact(StoredConstructorReading.extension C M H datum env next
      (SourceModelExtension.lookup _ _ _ _ growth)(constructors _ _ _ built)).
  - exact(StoredFormerLevels.extension _ _ _ _ _ growth(levels _ _ _ built)).
  - exact(level_syntax _ _ _ built).
Qed.
Variables(env:Env)(old:EnvModel env)(mode:CheckMode)(fuel sourceNp:nat)(decl:list ConstantInfo)
  (raw:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env).
Variable result:NestedConstructorConstruction.Result C M H env old mode fuel decl raw q out.
Local Abbreviation ctx:=(NestedConstructorConstruction.context C M H env old mode fuel decl raw q out result).
Local Abbreviation middle:=(NestedConstructorConstruction.middle C M H env old mode fuel decl raw q out result).
Local Abbreviation env2:=(InductiveBlocks.consBlockCtors(ctxNumParams ctx)(passCtors q)(passEnv q)).
Local Abbreviation datum:=(NestedStoredDatum.datum C M H env old mode fuel decl raw q out result).
Hypothesis shape:InductiveBlocks.blockShape sourceNp decl=Some raw.
Variable prior:SourceSignedFoundation.State C M H env old.
Local Definition installed:=SourceFoundation.semantic C M H env old
  (SourceStoredFoundation.foundation C M H env old(SourceSignedFoundation.stored C M H env old prior)).
Hypothesis verified:verifiedChecks mode=true.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)
  (OccChoice:P.Meta(V->@HoleAccessibility.Occ V))(TreeMeta:P.Meta(Accessibility.BT V)).
Theorem constructed:Built env2(em_cval middle)datum.
Proof.
  assert(meta:forall target,(forall n,ctxFind target n=Env_find env2 n)->StoredContainerCoverage.BlockOk env2 target datum).
  { intros target find;eapply NestedStoredMetadata.metadata with(sourceNp:=sourceNp)(decl:=decl);eassumption. }
  constructor.
  - reflexivity.
  - reflexivity.
  - eapply NestedStoredClause.clause with(sourceNp:=sourceNp)(decl:=decl);eassumption.
  - exact(StoredPresentationVisibility.own V env2(StoredCoverageTransport.context env2)datum(fun _=>eq_refl)eq_refl
      (meta(StoredCoverageTransport.context env2)(fun _=>eq_refl))).
  - exact meta.
  - exact(NestedStoredSignature.installed_signature C M H env old mode fuel decl raw q out result installed verified).
  - exact(NestedStoredSyntax.installed_syntax C M H env old mode fuel decl raw q out result installed verified).
  - exact(NestedStoredCtorReading.constructed C M H env old mode fuel sourceNp decl raw q out result shape installed verified TupleExt).
  - exact(NestedStoredLevels.constructed C M H env old mode fuel sourceNp decl raw q out result shape verified).
  - exact(NestedStoredLevelSyntax.holds C M H env old mode fuel decl raw q out result).
Qed.
End Presentation.
End NestedStoredPresentation.
Print Assumptions NestedStoredPresentation.constructed.
Print Assumptions NestedStoredPresentation.extension.
