(** Construct the canonical hole-type witness and exact parameter/hole
    context of a stored block from its accepted former stage. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockTail CoreKnot FormerCheckFacts FormerLookupFacts
  NestedConstructorConstruction NestedStageReadings NestedStoredDatum NestedStoredParameters
  NestedPassFacts SourceInstalledInvariant SourceServices SourceClaims SourceModelExtension
  SourceVariableBindings SourceOpenBindings AcceptedHoleContext InstalledMinorConstructor
  CanonicalHoleContext StoredConstructorReading StoredLfpDatum BlockHoleFacts FlatTeleAcc.
Import ListNotations.
Unset Implicit Arguments.
Module NestedStoredHoleContext.
Import BlockInstallation BlockPositivity UniformBlockInstall.
Section ContextReading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(mode:CheckMode)(fuel:nat)(decl:list ConstantInfo)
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
Hypothesis installed:SourceInstalledInvariant.Holds C M H env old.
Hypothesis verified:verifiedChecks mode=true.

Local Definition calls psi:=SourceInstalledInvariant.core C M H env old installed psi fuel mode verified.
Local Definition types psi ctor hc rho:=SourceServices.checked_type env old(CoreKnot.pureKnot mode fuel)calls ctor hc psi rho.
Lemma unique:NoDup(ctxNames ctx).
Proof. apply NestedStageReadings.names_unique. Qed.
Lemma index_fields:forall m ctor,nth_error cvs m=Some ctor->ids m=FormerCheckFacts.indices(ctxNumParams ctx)ctor.
Proof. intros m ctor member;cbn beta;rewrite(nth_error_nth _ _ InductiveBlocks.defaultCV member);reflexivity. Qed.
Local Definition member_facts m ctor member:=AcceptedHoleContext.member_facts C M H env env1 old first(fun _=>0)
  ops raw p(InductiveBlocks.blockRawRec raw)cvs ctx holes ids block_run context_run growth(types(fun _=>0))index_fields m ctor member.
Lemma parameters_bound:SourceOpenBindings.Bound(ctxParams ctx).
Proof.
  destruct(InstalledMinorConstructor.first_opened _ _ _ _ _ context_run)as[ctor[tail[member opened]]].
  destruct(member_facts 0 ctor member)as[closed[bounded rest]].
  exact(proj1(SourceOpenBindings.closed _ _ _ _ closed bounded opened)).
Qed.
Lemma parameter_context:forall psi,
  FlatTelescopeAccessibility.readFields 0(map fvarTypeD(ctxParams ctx))=StoredLfpDatum.params datum psi.
Proof.
  intro psi;destruct(InstalledMinorConstructor.first_opened _ _ _ _ _ context_run)as[ctor[tail[member opened]]].
  destruct(member_facts 0 ctor member)as[closed[bounded[strip rest]]].
  rewrite(CanonicalHoleContext.parameters _ _ _ _ _ _ closed bounded opened strip).
  change(FormerCheckFacts.parameters(ctxNumParams ctx)ctor=
    FormerCheckFacts.parameters(ctxNumParams ctx)(nth 0 cvs InductiveBlocks.defaultCV)).
  rewrite(nth_error_nth _ _ InductiveBlocks.defaultCV member);reflexivity.
Qed.
Theorem context:forall psi,
  SourceVariableBindings.ContextOf(ctxParams ctx++holes)=
    rev(StoredLfpDatum.params datum psi++CanonicalHoleContext.types ctx holes).
Proof.
  intro psi;rewrite CanonicalHoleContext.context,parameter_context with(psi:=psi);[reflexivity|].
  exact(proj1(proj2(proj2(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run))))).
Qed.
Local Abbreviation env2:=(InductiveBlocks.consBlockCtors(ctxNumParams ctx)(passCtors q)(passEnv q)).
Theorem hole_types:StoredConstructorReading.HoleTypes datum env2(ctxNumParams ctx)(CanonicalHoleContext.types ctx holes).
Proof.
  destruct(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run)as[_[_[_[len run]]]].
  assert(closed:forall m ctor caps,m<length(ctxNames ctx)->
    ctxFind ctx(nth m(ctxNames ctx)NAnon)=Some(CIInd ctor caps)->hasFvar(cv_type ctor)=false).
  { intros m ctor caps inside found.
    pose proof(FormerLookupFacts.member _ _ _ _ _ _ _ _ _ block_run context_run unique m ctor caps inside found)as member.
    exact(proj1(member_facts m ctor member)). }
  destruct(CanonicalHoleContext.holes ctx holes len parameters_bound run closed)as[count members].
  split;[exact count|intros m inside].
  destruct(members m inside)as[ctor[caps[ty[found[canonical equal]]]]].
  exists ctor,caps,ty;split;[|split;assumption].
  rewrite(FormerLookupFacts.context_find _ _ _ _ _ context_run)in found.
  exact(SourceModelExtension.lookup _ _ _ _(SourceModelExtension.grows _ _ _ _(NestedConstructorConstruction.middle_growth C M H env old mode fuel decl raw q out result))_ _ found).
Qed.
End ContextReading.
End NestedStoredHoleContext.
Print Assumptions NestedStoredHoleContext.hole_types.
