(** Construct the canonical hole-type witness and exact parameter/hole
    context of a stored block from its accepted former stage. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockTail CoreKnot FormerCheckFacts FormerLookupFacts
  NestedConstructorConstruction NestedStageReadings NestedStoredDatum NestedStoredParameters
  NestedPassFacts SourceInstalledInvariant SourceServices SourceClaims SourceModelExtension
  SourceVariableBindings SourceOpenBindings AcceptedHoleContext InstalledMinorConstructor
  CanonicalHoleContext StoredConstructorReading StoredLfpDatum BlockHoleFacts FlatTeleAcc
  AcceptedCrestGrading NestedStoredFieldReading NestedRootData SourceNestedDomains SourceFramedReading NormalTeleAcc.
Import ListNotations.
Unset Implicit Arguments.
Module NestedStoredCtorContext.
Import BlockInstallation BlockPositivity UniformBlockInstall.
Section ContextReading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(mode:CheckMode)(fuel sourceNp:nat)(decl:list ConstantInfo)
  (raw:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env).
Local Abbreviation ops:=(CoreKnot.opsAt mode fuel).
Variable result:NestedConstructorConstruction.Result C M H env old mode fuel decl raw q out.
Local Abbreviation ctx:=(NestedConstructorConstruction.context C M H env old mode fuel decl raw q out result).
Local Abbreviation holes:=(NestedConstructorConstruction.holes C M H env old mode fuel decl raw q out result).
Local Abbreviation first:=(NestedConstructorConstruction.first C M H env old mode fuel decl raw q out result).
Local Abbreviation env1:=(passEnv q).
Local Abbreviation cvs:=(passFormers q).
Local Abbreviation p:=(passShape q).
Local Abbreviation ids:=(fun m=>FormerCheckFacts.indices(ctxNumParams ctx)(nth m cvs InductiveBlocks.defaultCV)).
Local Abbreviation datum:=(NestedStoredDatum.datum C M H env old mode fuel decl raw q out result).
Local Definition facts:=NestedConstructorConstruction.source C M H env old mode fuel decl raw q out result.
Local Definition block_run:=NestedPassFacts.formers _ _ _ _ _ _ _ facts.
Local Definition context_run:=NestedPassFacts.context _ _ _ _ _ _ _ facts.
Local Definition growth:=NestedConstructorConstruction.first_growth C M H env old mode fuel decl raw q out result.
Hypothesis shape:InductiveBlocks.blockShape sourceNp decl=Some raw.
Hypothesis installed:SourceInstalledInvariant.Holds C M H env old.
Hypothesis verified:verifiedChecks mode=true.

Local Definition calls psi:=SourceInstalledInvariant.core C M H env old installed psi fuel mode verified.
Local Definition types psi ctor hc rho:=SourceServices.checked_type env old(CoreKnot.pureKnot mode fuel)calls ctor hc psi rho.
Lemma unique:NoDup(ctxNames ctx).
Proof. apply NestedStageReadings.names_unique. Qed.
Lemma index_fields:forall m ctor,nth_error cvs m=Some ctor->ids m=FormerCheckFacts.indices(ctxNumParams ctx)ctor.
Proof. intros m ctor member;cbn beta;rewrite(nth_error_nth _ _ InductiveBlocks.defaultCV member);reflexivity. Qed.
Theorem bindings:SourceOpenBindings.Bound(ctxParams ctx++holes).
Proof.
  eapply AcceptedCrestGrading.bindings with(env0:=env)(model0:=old)(model1:=first)(phi:=fun _=>0)
    (rawp:=raw)(isRec:=InductiveBlocks.blockRawRec raw)(ids:=ids).
  all:first[eassumption|exact block_run|exact context_run|exact unique|exact growth|exact(types(fun _=>0))|exact index_fields].
Qed.
Local Abbreviation data:=(fun m=>nth m(NestedConstructorConstruction.data C M H env old mode fuel decl raw q out result)[]).
Theorem domains:forall psi m d,m<length(ctxNames ctx)->In d(data m)->forall vars tail,
  openPisAtFvars(NestedRootData.arity d)(NestedRootData.crest d)(hiAt ctx 0)=Some(vars,tail)->
  NormalTelescopeAccessibility.FieldsEqOn C M H(em_cval first)env1 psi
    (fun rho rho'=>Sat(em_cval first)env1 psi(SourceVariableBindings.ContextOf(ctxParams ctx++holes))rho /\
      Sat(em_cval first)env1 psi(SourceVariableBindings.ContextOf(ctxParams ctx++holes))rho')
    (FlatTelescopeAccessibility.readFields(hiAt ctx 0)(map fvarTypeD vars))
    (FlatTelescopeAccessibility.readFields(hiAt ctx 0)(NestedRootData.fields d)).
Proof.
  intros psi m d bound inside vars tail run.
  destruct(NestedStoredFieldReading.checked C M H env old mode fuel sourceNp decl raw q out result shape m bound d inside)
    as[uniqueLevels[crest[ty[sv[trees[infer[sort[walk rest]]]]]]]].
  pose proof(SourceNestedDomains.domains C M H env1 first psi ops ctx
    (NestedStoredFieldReading.normal C M H env old mode fuel decl raw q out result verified psi)_ _ walk)as domains.
  cbn[SourceNestedDomains.Domains]in domains;rewrite Nat.add_0_r in domains.
  apply(domains vars tail run).
  apply(SourceFramedReading.of_context env1 first psi(SourceVariableBindings.ContextOf(ctxParams ctx++holes))).
  - exact(NestedStoredFieldReading.annotation C M H env old mode fuel sourceNp decl raw q out result shape verified psi m d inside).
  - intros rho rho' sat;exact sat.
Qed.
End ContextReading.
End NestedStoredCtorContext.
Print Assumptions NestedStoredCtorContext.domains.
