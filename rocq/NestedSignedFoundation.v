(** Retain the complete constructed nested family and every companion in
    the exact final recursor/table model. The recorded list is definitionally
    priorBlocks ++ [datum]; no family is replaced by a semantic oracle. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Semantics
  BlockParts BlockInstall BlockPositivity BlockTail CoreKnot HoleAcc
  NestedConstructorConstruction SourceModelExtension SourceSignedFoundation SourceSignedContext
  SourceStoredFoundation SourceFoundation SourceRecursorEvidence StoredCoverageTransport
  NestedStoredDatum NestedSignedContext NestedSignedGrowth NestedBlockFoundation NestedConstructedFields.
From ConLeche Require Import NestedBlockEtaBuilder NestedStoredRuntime StoredConstructorRuntime.
Import ListNotations.
Unset Implicit Arguments.
Module NestedSignedFoundation.
Import BlockInstallation BlockPositivity UniformBlockInstall.
Section Foundation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(mode:CheckMode)(fuel sourceNp:nat)(decl:list ConstantInfo)
  (raw:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env)
  (result:NestedConstructorConstruction.Result C M H env old mode fuel decl raw q out).
Variable final:EnvModel out.
Hypothesis final_growth:SourceModelExtension.Holds
  (InductiveBlocks.consBlockCtors
    (ctxNumParams(NestedConstructorConstruction.context C M H env old mode fuel decl raw q out result))
    (passCtors q)(passEnv q))
  (em_cval(NestedConstructorConstruction.middle C M H env old mode fuel decl raw q out result))out(em_cval final).
Hypothesis shape:InductiveBlocks.blockShape sourceNp decl=Some raw.
Variable prior:SourceSignedFoundation.State C M H env old.
Hypothesis verified:verifiedChecks mode=true.
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
  (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Hypothesis recursors:SourceRecursorEvidence.Holds out(em_cval final).
Local Definition current:=NestedSignedGrowth.context C M H env old mode fuel sourceNp decl raw q out result
  shape prior verified TupleExt OccChoice TreeMeta final final_growth(StoredCoverageTransport.context out)(fun _=>eq_refl).
Definition installed:SourceSignedFoundation.State C M H out final.
Proof.
  pose(found:=NestedBlockFoundation.assemble C M H env old mode fuel sourceNp decl raw q out result final final_growth
    shape prior verified OccChoice TupleExt TreeMeta recursors).
  pose(state := ({|
    SourceStoredFoundation.foundation:=found;
    SourceStoredFoundation.stored:=SourceSignedContext.recorded C M H _ _ _ current;
    SourceStoredFoundation.constructor_names:=NestedSignedGrowth.constructor_names C M H env old mode fuel sourceNp decl raw q out result
      shape prior final final_growth;
    SourceStoredFoundation.families:=NestedSignedGrowth.families C M H env old mode fuel sourceNp decl raw q out result
      shape prior verified TupleExt OccChoice TreeMeta;
    SourceStoredFoundation.metadata:=NestedSignedGrowth.metadata C M H env old mode fuel sourceNp decl raw q out result
      shape prior verified TupleExt OccChoice TreeMeta final final_growth;
    SourceStoredFoundation.widths:=SourceSignedContext.widths C M H _ _ _ current;
    SourceStoredFoundation.level_syntax:=SourceSignedContext.level_syntax C M H _ _ _ current
  |} : SourceStoredFoundation.State C M H out final)).
  refine({|SourceSignedFoundation.stored:=state;
    SourceSignedFoundation.signatures:=SourceSignedContext.signatures C M H _ _ _ current;
    SourceSignedFoundation.former_syntax:=SourceSignedContext.syntax C M H _ _ _ current;
    SourceSignedFoundation.constructor_readings:=SourceSignedContext.readings C M H _ _ _ current;
    SourceSignedFoundation.former_levels:=SourceSignedContext.levels C M H _ _ _ current;
    SourceSignedFoundation.eta_builders:=NestedBlockEtaBuilder.installed C M H env old mode fuel sourceNp decl raw q out result
      final final_growth shape prior verified OccChoice TupleExt TreeMeta
      (SourceSignedFoundation.eta_builders C M H env old prior);
    SourceSignedFoundation.constructor_runtime:=_|}).
  change(StoredConstructorRuntime.Coverage C M H out(em_cval final)
    (SourceStoredFoundation.blocks C M H env old(SourceSignedFoundation.stored C M H env old prior)++
      [NestedStoredDatum.datum C M H env old mode fuel decl raw q out result])).
  apply StoredConstructorRuntime.coverage_append.
  - exact(StoredConstructorRuntime.coverage_extension C M H env(em_cval old)out(em_cval final)_
      (NestedConstructedFields.old_extension C M H env old mode fuel decl raw q out result final final_growth)
      (SourceSignedFoundation.constructor_runtime C M H env old prior)).
  - intros d member;destruct member as[<-|[]].
    exact(NestedStoredRuntime.constructed C M H env old mode fuel sourceNp decl raw q out result
      final final_growth shape prior verified TupleExt OccChoice TreeMeta).
Defined.
Theorem blocks:SourceStoredFoundation.blocks C M H out final(SourceSignedFoundation.stored C M H out final installed)=
  SourceStoredFoundation.blocks C M H env old(SourceSignedFoundation.stored C M H env old prior)++
    [NestedStoredDatum.datum C M H env old mode fuel decl raw q out result].
Proof. reflexivity. Qed.
Theorem growth:SourceModelExtension.Holds env(em_cval old)out(em_cval final).
Proof. exact(NestedConstructedFields.old_extension C M H env old mode fuel decl raw q out result final final_growth). Qed.
End Foundation.
End NestedSignedFoundation.
Print Assumptions NestedSignedFoundation.installed.
Print Assumptions NestedSignedFoundation.blocks.
