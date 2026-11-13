(** The old recorded capability syntax and the newly checked block supply
    all capability laws in an arbitrary final model, before its persistent
    foundation is assembled. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockTail CoreKnot HoleAcc SourceModelExtension
  SourceSignedFoundation SourceStoredFoundation StoredCapabilitySyntax
  NestedConstructorConstruction NestedStoredDatum NestedConstructedFields
  NestedStoredCapabilities SourceConstructedFullContext.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedCapabilities.
Import BlockInstallation BlockPositivity UniformBlockInstall.
Section Construction.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(mode:CheckMode)(fuel sourceNp:nat)(decl:list ConstantInfo)
  (raw:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env)
  (result:NestedConstructorConstruction.Result C M H env old mode fuel decl raw q out).
Local Abbreviation ctx:=(NestedConstructorConstruction.context C M H env old mode fuel decl raw q out result).
Local Abbreviation envC:=(InductiveBlocks.consBlockCtors(ctxNumParams ctx)(passCtors q)(passEnv q)).
Local Abbreviation modelC:=(NestedConstructorConstruction.middle C M H env old mode fuel decl raw q out result).
Variable final:EnvModel out.
Hypothesis final_growth:SourceModelExtension.Holds
  (InductiveBlocks.consBlockCtors
    (ctxNumParams(NestedConstructorConstruction.context C M H env old mode fuel decl raw q out result))
    (passCtors q)(passEnv q))
  (em_cval(NestedConstructorConstruction.middle C M H env old mode fuel decl raw q out result))out(em_cval final).
Hypothesis shape:InductiveBlocks.blockShape sourceNp decl=Some raw.
Variable prior:SourceSignedFoundation.State C M H env old.
Hypothesis prior_capabilities:StoredCapabilitySyntax.Coverage env
  (SourceStoredFoundation.blocks C M H env old(SourceSignedFoundation.stored C M H env old prior)).
Hypothesis verified:verifiedChecks mode=true.
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
  (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Lemma old_middle:SourceModelExtension.Holds env(em_cval old)envC(em_cval modelC).
Proof.
  eapply SourceModelExtension.trans.
  - exact(SourceModelExtension.grows _ _ _ _(NestedConstructorConstruction.first_growth C M H env old mode fuel decl raw q out result)).
  - exact(SourceModelExtension.grows _ _ _ _(NestedConstructorConstruction.middle_growth C M H env old mode fuel decl raw q out result)).
Qed.
Theorem middle_blocks:StoredCapabilitySyntax.Coverage envC
  (SourceStoredFoundation.blocks C M H env old(SourceSignedFoundation.stored C M H env old prior)++
    [NestedStoredDatum.datum C M H env old mode fuel decl raw q out result]).
Proof.
  apply StoredCapabilitySyntax.append.
  - exact(StoredCapabilitySyntax.coverage_extension env envC(SourceModelExtension.lookup _ _ _ _ old_middle)_ prior_capabilities).
  - intros d member;destruct member as[<-|[]].
    exact(NestedStoredCapabilities.constructed C M H env old mode fuel sourceNp decl raw q out result shape).
Qed.
Theorem middle:StoredCapabilitySyntax.Coverage envC
  (SourceConstructedFullContext.allBlocks C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta).
Proof. exact middle_blocks. Qed.
Theorem constructed:StoredCapabilitySyntax.Coverage out
  (SourceStoredFoundation.blocks C M H env old(SourceSignedFoundation.stored C M H env old prior)++
    [NestedStoredDatum.datum C M H env old mode fuel decl raw q out result]).
Proof.
  exact(StoredCapabilitySyntax.coverage_extension envC out(SourceModelExtension.lookup _ _ _ _ final_growth)_ middle_blocks).
Qed.
Theorem all_blocks:StoredCapabilitySyntax.Coverage out
  (SourceConstructedFullContext.allBlocks C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta).
Proof. exact constructed. Qed.
End Construction.
End SourceConstructedCapabilities.
Print Assumptions SourceConstructedCapabilities.constructed.
