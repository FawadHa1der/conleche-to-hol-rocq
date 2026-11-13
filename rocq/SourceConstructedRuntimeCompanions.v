(** Actual constructor construction and the final model extension provide
    both runtime companions before the final foundation is assembled. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockTail CoreKnot HoleAcc SourceModelExtension
  SourceSignedFoundation SourceStoredFoundation SourceEtaBuilder StoredConstructorRuntime
  NestedConstructorConstruction NestedStoredDatum NestedConstructedFields
  NestedBlockEtaBuilder NestedStoredRuntime SourceConstructedFullContext.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedRuntimeCompanions.
Import BlockInstallation BlockPositivity UniformBlockInstall.
Section Construction.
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
Theorem eta:SourceEtaBuilder.Holds out(em_cval final).
Proof.
  exact(NestedBlockEtaBuilder.installed C M H env old mode fuel sourceNp decl raw q out result
    final final_growth shape prior verified OccChoice TupleExt TreeMeta
    (SourceSignedFoundation.eta_builders C M H env old prior)).
Qed.
Theorem constructors:StoredConstructorRuntime.Coverage C M H out(em_cval final)
  (SourceStoredFoundation.blocks C M H env old(SourceSignedFoundation.stored C M H env old prior)++
    [NestedStoredDatum.datum C M H env old mode fuel decl raw q out result]).
Proof.
  apply StoredConstructorRuntime.coverage_append.
  - exact(StoredConstructorRuntime.coverage_extension C M H env(em_cval old)out(em_cval final)_
      (NestedConstructedFields.old_extension C M H env old mode fuel decl raw q out result final final_growth)
      (SourceSignedFoundation.constructor_runtime C M H env old prior)).
  - intros d member;destruct member as[<-|[]].
    exact(NestedStoredRuntime.constructed C M H env old mode fuel sourceNp decl raw q out result
      final final_growth shape prior verified TupleExt OccChoice TreeMeta).
Qed.
Theorem all_blocks:StoredConstructorRuntime.Coverage C M H out(em_cval final)
  (SourceConstructedFullContext.allBlocks C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta).
Proof. exact constructors. Qed.
End Construction.
End SourceConstructedRuntimeCompanions.
Print Assumptions SourceConstructedRuntimeCompanions.eta.
Print Assumptions SourceConstructedRuntimeCompanions.constructors.
