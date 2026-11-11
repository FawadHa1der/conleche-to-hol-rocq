(** The actual recursor/table tail cannot introduce inductive formers.
    Once its semantic model extends the constructed middle model, all
    recorded nested-family clauses and readings persist unchanged. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockTail CoreKnot HoleAcc SourceModelExtension
  SourceSignedFoundation SourceStoredFoundation SourceSignedContext
  NestedConstructorConstruction NestedStoredDatum NestedStoredCoverage NestedStoredPresentation NestedSignedContext
  StoredLfpDatum StoredContainerCoverage StoredContainerGrowth StoredCoverageTransport
  StoredPresentationVisibility StoredSignatureCoverage StoredFormerSyntax StoredCtorCoverage StoredFormerLevels
  SourceTableModel GeneralBlockUnits NestedPassFacts BlockHoleFacts.
Import ListNotations.
Unset Implicit Arguments.
Module NestedSignedGrowth.
Import BlockInstallation BlockPositivity UniformBlockInstall.
Section Growth.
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
Hypothesis verified:verifiedChecks mode=true.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)
  (OccChoice:P.Meta(V->@HoleAccessibility.Occ V))(TreeMeta:P.Meta(Accessibility.BT V)).
Local Definition current:=NestedSignedContext.context C M H env old mode fuel sourceNp decl raw q out result
  shape prior verified TupleExt OccChoice TreeMeta(StoredCoverageTransport.context env2)(fun _=>eq_refl).
Local Definition blocks:=StoredContainerCoverage.blocks C M H(em_cval middle)
  (StoredPresentationVisibility.presentations C M H env2(em_cval middle)(SourceSignedContext.recorded C M H _ _ _ current)).
Local Definition complete:=NestedSignedContext.complete C M H env old mode fuel sourceNp decl raw q out result shape prior.
Lemma inductive_back:forall n cv caps,Env_find out n=Some(CIInd cv caps)->Env_find env2 n=Some(CIInd cv caps).
Proof.
  intros n cv caps found.
  destruct(checkBlockTail_run _ _ _ _(NestedConstructorConstruction.tail C M H env old mode fuel decl raw q out result))
    as[rows[recs[indices[checked tables]]]].
  rewrite(SourceTableModel.lookup _ _(checkBlockTables_constants _ _ _ _ tables))in found.
  apply GeneralBlockUnits.recursor_back in found.
  pose proof(NestedPassFacts.context _ _ _ _ _ _ _
    (NestedConstructorConstruction.source C M H env old mode fuel decl raw q out result))as contextRun.
  change(Env_find(InductiveBlocks.consBlockCtors(ctxNumParams ctx)(passCtors q)(passEnv q))n=Some(CIInd cv caps)).
  rewrite(proj1(proj2(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ contextRun))));exact found.
Qed.
Variable next:EnvModel out.
Hypothesis growth:SourceModelExtension.Holds env2(em_cval middle)out(em_cval next).
Lemma constructor_names:StoredContainerGrowth.ConstructorNames out.
Proof.
  intros n cv caps found;apply Forall_forall;intros name inside.
  destruct(proj1(Forall_forall _ _)(proj1 complete n cv caps(inductive_back n cv caps found))name inside)
    as[ci lookup].
  exists ci;exact(SourceModelExtension.lookup _ _ _ _ growth _ _ lookup).
Qed.
Lemma families:StoredCoverageTransport.AllFamilies out blocks.
Proof.
  intros n cv caps found nq;exact(proj1(proj2 complete)n cv caps(inductive_back n cv caps found)nq).
Qed.
Lemma metadata:StoredCoverageTransport.Metadata out blocks.
Proof.
  intros target find d inside;apply(StoredContainerGrowth.block env2 out(StoredCoverageTransport.context env2)target
    (SourceModelExtension.lookup _ _ _ _ growth)(fun _=>eq_refl)find(proj1 complete)V d).
  exact(proj2(proj2 complete)(StoredCoverageTransport.context env2)(fun _=>eq_refl)d inside).
Qed.
Definition recorded:=StoredPresentationVisibility.transport C M H env2 out(em_cval middle)(em_cval next)growth
  (SourceSignedContext.recorded C M H _ _ _ current).
Definition context:forall target,(forall n,ctxFind target n=Env_find out n)->SourceSignedContext.Holds C M H out(em_cval next)target.
Proof.
  intros target find;refine({|SourceSignedContext.recorded:=recorded|}).
  - exact(StoredCoverageTransport.cover V out blocks families metadata target find).
  - eapply StoredSignatureCoverage.extension;[exact growth| |exact(SourceSignedContext.signatures C M H _ _ _ current)].
    exact(StoredPresentationVisibility.visible C M H env2(em_cval middle)(SourceSignedContext.recorded C M H _ _ _ current)).
  - exact(StoredFormerSyntax.coverage_extension _ _ _ _ _ growth(SourceSignedContext.syntax C M H _ _ _ current)).
  - exact(StoredCtorCoverage.extension C M H env2 out(SourceModelExtension.lookup _ _ _ _ growth)_
      (SourceSignedContext.readings C M H _ _ _ current)).
  - exact(StoredFormerLevels.coverage_extension _ _ _ _ _ growth(SourceSignedContext.levels C M H _ _ _ current)).
  - exact(SourceSignedContext.widths C M H _ _ _ current).
  - exact(SourceSignedContext.level_syntax C M H _ _ _ current).
Defined.
End Growth.
End NestedSignedGrowth.
Print Assumptions NestedSignedGrowth.context.
