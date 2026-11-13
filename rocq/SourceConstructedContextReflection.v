(** The actual constructor-stage witness discharges every environment,
    source-service, root-support and stored-family premise of ancestor
    context reflection. Both sides use the same constructed models. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockTail CoreKnot NestedPosDeriv NestedPassFacts
  NestedConstructorConstruction SourceConstructorContext SourceSignedFoundation SourceStoredFoundation
  SourceFoundation SourceInstalledInvariant SourceInstalledResolution SourceResolveStored SourceResolveSyntax
  SourceDataInvariant SourceTablePresence SourceModelExtension EnvironmentGrowth
  SourceSignedContext StoredPresentationVisibility StoredContainerCoverage StoredFormerSyntax
  SourceNodeContextReflection SourceNodeReadyMotive SourceIndependentContextReflection SourceAcceptedRootReflection
  SourceKnot AcceptedBlockFrames SourceStackBindings.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedContextReflection.
Import BlockInstallation BlockPositivity UniformBlockInstall NestedPositivity.
Section Constructed.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(prior:SourceSignedFoundation.State C M H env old)
  (mode:CheckMode)(fuel:nat)(decl:list ConstantInfo)(raw:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env)
  (result:NestedConstructorConstruction.Result C M H env old mode fuel decl raw q out).
Hypothesis verified:verifiedChecks mode=true.
Local Abbreviation ctx:=(NestedConstructorConstruction.context C M H env old mode fuel decl raw q out result).
Local Abbreviation holes:=(NestedConstructorConstruction.holes C M H env old mode fuel decl raw q out result).
Local Abbreviation facts:=(NestedConstructorConstruction.source C M H env old mode fuel decl raw q out result).
Local Abbreviation first:=(NestedConstructorConstruction.first C M H env old mode fuel decl raw q out result).
Local Abbreviation middle:=(NestedConstructorConstruction.middle C M H env old mode fuel decl raw q out result).
Local Abbreviation envC:=(InductiveBlocks.consBlockCtors(ctxNumParams ctx)(passCtors q)(passEnv q)).
Local Abbreviation root:=(ctxParams ctx++holes).
Local Abbreviation state:=(SourceSignedFoundation.stored C M H env old prior).
Local Abbreviation foundation:=(SourceStoredFoundation.foundation C M H env old state).
Definition signed:=SourceSignedContext.former C M H env old prior(CoreKnot.opsAt mode fuel)raw
  (InductiveBlocks.blockRawRec raw)(passEnv q)(passFormers q)(passShape q)ctx holes(em_cval first)
  (NestedPassFacts.formers _ _ _ _ _ _ _ facts)(NestedPassFacts.context _ _ _ _ _ _ _ facts)
  (SourceConstructorContext.first_extension C M H env old mode fuel decl raw q out result).
Local Abbreviation presentations:=(StoredPresentationVisibility.presentations C M H(passEnv q)(em_cval first)
  (SourceSignedContext.recorded C M H _ _ _ signed)).
Lemma tables:forall e (cv:Name->(Name->nat)->V) e' (cv':Name->(Name->nat)->V),EnvironmentGrowth.Grows e cv e' cv'->env_tables e'=env_tables e.
Proof. intros e cv e' cv' growth;induction growth;[reflexivity|exact IHgrowth]. Qed.
Lemma present:forall e (cv:Name->(Name->nat)->V) e' (cv':Name->(Name->nat)->V),EnvironmentGrowth.Grows e cv e' cv'->SourceTablePresence.Holds e->SourceTablePresence.Holds e'.
Proof.
  intros e cv e' cv' growth;induction growth;intro old_presence;[exact old_presence|].
  apply SourceTablePresence.cons;[apply IHgrowth;exact old_presence|assumption].
Qed.
Theorem root_reflection:forall phi,SourceIndependentContextReflection.Reflect(passEnv q)envC(em_cval first)(em_cval middle)phi root.
Proof.
  intro phi;apply(SourceAcceptedRootReflection.checked env(passEnv q)envC(em_cval first)(em_cval middle)
    (CoreKnot.opsAt mode fuel)raw(passShape q)(InductiveBlocks.blockRawRec raw)(passFormers q)ctx holes).
  - exact(NestedPassFacts.formers _ _ _ _ _ _ _ facts).
  - exact(NestedPassFacts.context _ _ _ _ _ _ _ facts).
  - apply(NestedPassFacts.names_unique _ _ _ _ _ _ _ facts).
    destruct(checkBlock_run _ _ _ _ _(NestedConstructorConstruction.accepted_run C M H env old mode fuel decl raw q out result))as[ctors[names rest]];exact names.
  - exact(SourceResolveStored.types env(SourceInstalledResolution.stored env(SourceFoundation.resolution C M H env old foundation))).
  - exact(SourceConstructorContext.constructor_extension C M H env old mode fuel decl raw q out result).
  - exact(tables _ _ _ _(NestedConstructorConstruction.middle_growth C M H env old mode fuel decl raw q out result)).
  - apply(present _ _ _ _(NestedConstructorConstruction.first_growth C M H env old mode fuel decl raw q out result)).
    exact(SourceDataInvariant.table_presence env(em_cval old)
      (SourceInstalledInvariant.data C M H env old(SourceFoundation.semantic C M H env old foundation))).
Qed.
Definition Ready phi prog:=SourceIndependentContextReflection.Reflect(passEnv q)envC(em_cval first)(em_cval middle)phi
  (SourceStackBindings.vars ctx root prog).
Theorem derived:forall phi j trees,PosD(CoreKnot.opsAt mode fuel)(passEnv q)ctx j trees->
  SourceNodeReadyMotive.Result ctx root(Ready phi)j trees.
Proof.
  intros phi j trees deriv.
  eapply(SourceNodeContextReflection.derived C M H(passEnv q)first envC(em_cval middle)phi mode ctx root
    (SourceConstructorContext.constructor_extension C M H env old mode fuel decl raw q out result)
    presentations(SourceSignedContext.coverage C M H _ _ _ signed)
    (SourceSignedContext.signatures C M H _ _ _ signed)(SourceSignedContext.syntax C M H _ _ _ signed)
    (SourceSignedContext.readings C M H _ _ _ signed)).
  - intros f;exact(SourceKnot.infer_sound _ _ _ _(NestedConstructorConstruction.first_calls C M H env old mode fuel decl raw q out result phi mode f verified)).
  - intros f;exact(SourceKnot.defeq_sound _ _ _ _(NestedConstructorConstruction.first_calls C M H env old mode fuel decl raw q out result phi mode f verified)).
  - intros f;exact(SourceKnot.eager_sound _ _ _ _(NestedConstructorConstruction.first_calls C M H env old mode fuel decl raw q out result phi mode f verified)).
  - intros f;exact(SourceKnot.whnf_sound _ _ _ _(NestedConstructorConstruction.first_calls C M H env old mode fuel decl raw q out result phi mode f verified)).
  - exact(AcceptedBlockFrames.depth _ _ _ _ _(NestedPassFacts.context _ _ _ _ _ _ _ facts)).
  - exact(root_reflection phi).
  - exact deriv.
Qed.
End Constructed.
End SourceConstructedContextReflection.
Print Assumptions SourceConstructedContextReflection.derived.
