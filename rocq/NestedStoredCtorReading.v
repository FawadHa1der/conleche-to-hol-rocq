(** The actual general-block construction supplies the full recorded
    constructor reading companion. No constructor semantic kit is assumed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockTail CoreKnot FormerCheckFacts
  NestedConstructorConstruction NestedStageReadings NestedStoredDatum NestedStoredMetadata
  NestedStoredConstructorValue NestedStoredConstructorParams NestedStoredParameters
  SourceInstalledInvariant SourceDeclaration SourceClaims CtorCheckFacts ConstructorGroupFacts
  StoredLfpDatum StoredConstructorReading SatisfiedSpine FittedContext
  NestedStoredCtorMetadata NestedStoredCtorCanonical ResolvedReading SourceModelExtension CanonicalCrestSupport.
Import ListNotations.
Unset Implicit Arguments.
Module NestedStoredCtorReading.
Import BlockInstallation BlockPositivity UniformBlockInstall.
Section Metadata.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(mode:CheckMode)(fuel sourceNp:nat)(decl:list ConstantInfo)
  (raw:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env).
Local Abbreviation ops:=(CoreKnot.opsAt mode fuel).
Variable result:NestedConstructorConstruction.Result C M H env old mode fuel decl raw q out.
Local Abbreviation ctx:=(NestedConstructorConstruction.context C M H env old mode fuel decl raw q out result).
Local Abbreviation first:=(NestedConstructorConstruction.first C M H env old mode fuel decl raw q out result).
Local Abbreviation datum:=(NestedStoredDatum.datum C M H env old mode fuel decl raw q out result).
Local Abbreviation cv:=(em_cval first).
Local Abbreviation env1:=(passEnv q).
Hypothesis shape:InductiveBlocks.blockShape sourceNp decl=Some raw.
Hypothesis installed:SourceInstalledInvariant.Holds C M H env old.
Hypothesis verified:verifiedChecks mode=true.
Local Abbreviation env2:=(InductiveBlocks.consBlockCtors(ctxNumParams ctx)(passCtors q)(passEnv q)).
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g).
Theorem constructed:StoredConstructorReading.Holds C M H datum env2.
Proof.
  constructor;[reflexivity|].
  intros m inside j below.
  destruct(NestedStoredCtorMetadata.selected C M H env old mode fuel sourceNp decl raw q out result
    shape installed verified TupleExt m inside j below)
    as[ctor[nf[found[closed[bounded[declared[supported[levels params]]]]]]]].
  destruct(NestedStoredConstructorValue.selected C M H env old mode fuel decl raw q out result m j below)
    as[cs[ctor'[nf'[row[item name]]]]].
  pose proof(NestedStoredMetadata.constructor_lookup C M H env old mode fuel decl raw q out result m cs row j ctor' nf' item)as found'.
  rewrite name in found;rewrite found in found';inversion found';subst ctor' nf'.
  exists ctor,(ctxNumParams ctx),nf;constructor.
  - rewrite name;exact found.
  - exact closed.
  - exact bounded.
  - exact declared.
  - eapply ResolvedReading.constsResolve_extend;[|exact supported].
    exact(SourceModelExtension.lookup _ _ _ _(SourceModelExtension.grows _ _ _ _(NestedConstructorConstruction.middle_growth C M H env old mode fuel decl raw q out result))).
  - exact levels.
  - exact params.
  - exact(NestedStoredCtorCanonical.canonical C M H env old mode fuel sourceNp decl raw q out result
      shape installed verified m cs inside row j ctor nf item).
  - intros crest run;exact(CanonicalCrestSupport.resolved _ _ _ _ _ _ supported run).
Qed.
End Metadata.
End NestedStoredCtorReading.
Print Assumptions NestedStoredCtorReading.constructed.
