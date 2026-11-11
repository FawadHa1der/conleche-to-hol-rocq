(** Accepted full nested constructor installation appends its concrete
    presentation to the previously recorded families. The exact returned
    model supports all stored companions and complete container lookup;
    final recursor runtime laws are assembled separately. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockTail CoreKnot HoleAcc SourceModelExtension
  SourceSignedFoundation SourceStoredFoundation SourceFoundation SourceSignedContext
  NestedConstructorConstruction NestedStoredDatum NestedStoredCoverage NestedStoredPresentation
  StoredLfpDatum StoredContainerCoverage StoredContainerGrowth StoredCoverageTransport
  StoredPresentationVisibility StoredPresentationAppend StoredSignatureCoverage StoredFormerSyntax
  StoredCtorCoverage StoredFormerLevels StoredLevelSyntax.
Import ListNotations.
Unset Implicit Arguments.
Module NestedSignedContext.
Import BlockInstallation BlockPositivity UniformBlockInstall.
Section Construction.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(mode:CheckMode)(fuel sourceNp:nat)(decl:list ConstantInfo)
  (raw:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env).
Variable result:NestedConstructorConstruction.Result C M H env old mode fuel decl raw q out.
Local Abbreviation ctx:=(NestedConstructorConstruction.context C M H env old mode fuel decl raw q out result).
Local Abbreviation middle:=(NestedConstructorConstruction.middle C M H env old mode fuel decl raw q out result).
Local Abbreviation env2:=(InductiveBlocks.consBlockCtors(ctxNumParams ctx)(passCtors q)(passEnv q)).
Local Abbreviation datum:=(NestedStoredDatum.datum C M H env old mode fuel decl raw q out result).
Hypothesis shape:InductiveBlocks.blockShape sourceNp decl=Some raw.
Variable prior:SourceSignedFoundation.State C M H env old.
Local Definition stored:=SourceSignedFoundation.stored C M H env old prior.
Local Definition oldBlocks:=SourceStoredFoundation.blocks C M H env old stored.
Hypothesis verified:verifiedChecks mode=true.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)
  (OccChoice:P.Meta(V->@HoleAccessibility.Occ V))(TreeMeta:P.Meta(Accessibility.BT V)).
Definition growth:=NestedStoredCoverage.extension C M H env old mode fuel decl raw q out result.
Definition own:=NestedStoredPresentation.constructed C M H env old mode fuel sourceNp decl raw q out result
  shape prior verified TupleExt OccChoice TreeMeta.
Definition previous:=StoredPresentationVisibility.transport C M H env env2(em_cval old)(em_cval middle)growth
  (SourceStoredFoundation.stored C M H env old stored).
Definition recorded:=StoredPresentationAppend.append C M H env2(em_cval middle)previous
  (NestedStoredPresentation.recorded C M H env2(em_cval middle)datum own).
Lemma blocks:StoredContainerCoverage.blocks C M H(em_cval middle)
  (StoredPresentationVisibility.presentations C M H env2(em_cval middle)recorded)=oldBlocks++[datum].
Proof. reflexivity. Qed.
Lemma complete:StoredContainerGrowth.ConstructorNames env2 /\
  StoredCoverageTransport.AllFamilies env2(oldBlocks++[datum]) /\
  StoredCoverageTransport.Metadata env2(oldBlocks++[datum]).
Proof.
  exact(NestedStoredCoverage.extend C M H env old mode fuel sourceNp decl raw q out result shape oldBlocks
    (SourceStoredFoundation.constructor_names C M H env old stored)
    (SourceStoredFoundation.families C M H env old stored)
    (SourceStoredFoundation.metadata C M H env old stored)).
Qed.
Definition context:forall target,(forall n,ctxFind target n=Env_find env2 n)->
  SourceSignedContext.Holds C M H env2(em_cval middle)target.
Proof.
  intros target find;refine({|SourceSignedContext.recorded:=recorded|}).
  - rewrite blocks;exact(StoredCoverageTransport.cover V env2(oldBlocks++[datum])
      (proj1(proj2 complete))(proj2(proj2 complete))target find).
  - rewrite blocks;apply StoredSignatureCoverage.append.
    + eapply StoredSignatureCoverage.extension;[exact growth| |exact(SourceSignedFoundation.signatures C M H env old prior)].
      intros d member;exact(StoredPresentationVisibility.visible C M H env(em_cval old)
        (SourceStoredFoundation.stored C M H env old stored)d member).
    + intros d[<-|[]];exact(NestedStoredPresentation.signature C M H _ _ _ own).
  - rewrite blocks;apply StoredFormerSyntax.coverage_append.
    + exact(StoredFormerSyntax.coverage_extension _ _ _ _ _ growth(SourceSignedFoundation.former_syntax C M H env old prior)).
    + intros d[<-|[]];exact(NestedStoredPresentation.syntax C M H _ _ _ own).
  - rewrite blocks;apply StoredCtorCoverage.append.
    + exact(StoredCtorCoverage.extension C M H env env2(SourceModelExtension.lookup _ _ _ _ growth)_
        (SourceSignedFoundation.constructor_readings C M H env old prior)).
    + intros d[<-|[]];exact(NestedStoredPresentation.constructors C M H _ _ _ own).
  - rewrite blocks;apply StoredFormerLevels.coverage_append.
    + exact(StoredFormerLevels.coverage_extension _ _ _ _ _ growth(SourceSignedFoundation.former_levels C M H env old prior)).
    + intros d[<-|[]];exact(NestedStoredPresentation.levels C M H _ _ _ own).
  - rewrite blocks;intros d member;apply in_app_iff in member as[member|member].
    + exact(SourceStoredFoundation.widths C M H env old stored d member).
    + destruct member as[<-|[]];exact(NestedStoredPresentation.width C M H _ _ _ own).
  - rewrite blocks;intros d member;apply in_app_iff in member as[member|member].
    + exact(SourceStoredFoundation.level_syntax C M H env old stored d member).
    + destruct member as[<-|[]];exact(NestedStoredPresentation.level_syntax C M H _ _ _ own).
Defined.
End Construction.
End NestedSignedContext.
Print Assumptions NestedSignedContext.context.
