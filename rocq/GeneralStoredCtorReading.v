(** The actual general-block construction supplies the full recorded
    constructor reading companion. No constructor semantic kit is assumed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockTail CoreKnot FormerCheckFacts
  GeneralBlockConstruction GeneralBlockReadings GeneralStoredDatum GeneralStoredMetadata
  GeneralStoredConstructorValue GeneralStoredConstructorParams GeneralStoredParameters
  SourceInstalledInvariant SourceDeclaration SourceClaims CtorCheckFacts ConstructorGroupFacts
  StoredLfpDatum StoredConstructorReading SatisfiedSpine FittedContext
  GeneralStoredCtorMetadata GeneralStoredCtorCanonical ResolvedReading SourceModelExtension CanonicalCrestSupport.
Import ListNotations.
Unset Implicit Arguments.
Module GeneralStoredCtorReading.
Import BlockInstallation BlockPositivity UniformBlockInstall.
Section Metadata.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(mode:CheckMode)(fuel sourceNp:nat)(decl:list ConstantInfo)
  (raw:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env).
Local Abbreviation ops:=(CoreKnot.opsAt mode fuel).
Variable result:GeneralBlockConstruction.Result C M H env old ops raw q out.
Local Abbreviation ctx:=(GeneralBlockConstruction.context C M H env old ops raw q out result).
Local Abbreviation first:=(GeneralBlockConstruction.first C M H env old ops raw q out result).
Local Abbreviation datum:=(GeneralStoredDatum.datum C M H env old mode fuel raw q out result).
Local Abbreviation cv:=(em_cval first).
Local Abbreviation env1:=(passEnv q).
Hypothesis shape:InductiveBlocks.blockShape sourceNp decl=Some raw.
Hypothesis installed:SourceInstalledInvariant.Holds C M H env old.
Hypothesis verified:verifiedChecks mode=true.
Hypothesis accepted:checkBlock ops env decl raw=ret out.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g).
Theorem constructed:StoredConstructorReading.Holds C M H datum out.
Proof.
  constructor;[reflexivity|].
  intros m inside j below.
  destruct(GeneralStoredCtorMetadata.selected C M H env old mode fuel sourceNp decl raw q out result
    shape installed verified accepted TupleExt m inside j below)
    as[ctor[nf[found[closed[bounded[declared[supported[levels params]]]]]]]].
  destruct(GeneralStoredConstructorValue.selected C M H env old mode fuel raw q out result m j below)
    as[cs[ctor'[nf'[row[item name]]]]].
  pose proof(GeneralStoredMetadata.constructor_lookup C M H env old mode fuel raw q out result m cs row j ctor' nf' item)as found'.
  rewrite name in found;rewrite found in found';inversion found';subst ctor' nf'.
  exists ctor,(ctxNumParams ctx),nf;constructor.
  - rewrite name;exact found.
  - exact closed.
  - exact bounded.
  - exact declared.
  - eapply ResolvedReading.constsResolve_extend;[|exact supported].
    exact(SourceModelExtension.lookup _ _ _ _(GeneralBlockReadings.first_extension C M H env old mode fuel raw q out result)).
  - exact levels.
  - exact params.
  - exact(GeneralStoredCtorCanonical.canonical C M H env old mode fuel sourceNp decl raw q out result
      shape installed verified accepted m cs inside row j ctor nf item).
  - intros crest run;exact(CanonicalCrestSupport.resolved _ _ _ _ _ _ supported run).
Qed.
End Metadata.
End GeneralStoredCtorReading.
Print Assumptions GeneralStoredCtorReading.constructed.
