(** Construct the complete canonical telescope clause of each stored
    constructor directly from its accepted source checks and retained walk. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics OpenTyping
  BlockParts BlockInstall BlockPositivity BlockRecursor BlockTail CoreKnot FormerCheckFacts
  NestedConstructorConstruction NestedStageReadings NestedStoredDatum NestedStoredParameters
  NestedPassFacts SourceInstalledInvariant SourceServices SourceClaims
  SourceVariableBindings SourceOpenBindings AcceptedCrestGrading AcceptedCrestContext
  ParameterContextBridge SourceFramedReading SourceFieldAccessibility FlatTeleAcc NormalTeleAcc
  FlatBlockAccess RecordedConstructorChecks ConstructorStageConditions
  NestedStoredCtorContext NestedStoredHoleContext CanonicalHoleContext CanonicalCrestSyntax
  StoredConstructorReading StoredLfpDatum SourcePassUniform BlockHoleFacts
  CtorDataExtraction ConstructorBatchFacts NestedStoredResultFit FieldWalkFacts FieldInvariants FlatPosMono
  NestedDataRows NestedRootData NestedTelescopeInputs NestedPosShape SourceNestedReading SourceNestedBlockAccessibility NestedStoredFieldReading.
Import ListNotations.
Unset Implicit Arguments.
Module NestedStoredCtorCanonical.
Import BlockInstallation BlockPositivity UniformBlockInstall OpenTyping.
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
Local Abbreviation cv:=(em_cval first).
Local Abbreviation cvs:=(passFormers q).
Local Abbreviation p:=(passShape q).
Local Abbreviation data:=(fun m=>nth m(NestedConstructorConstruction.data C M H env old mode fuel decl raw q out result)[]).
Local Abbreviation ids:=(fun m=>FormerCheckFacts.indices(ctxNumParams ctx)(nth m cvs InductiveBlocks.defaultCV)).
Local Definition facts:=NestedConstructorConstruction.source C M H env old mode fuel decl raw q out result.
Local Definition block_run:=NestedPassFacts.formers _ _ _ _ _ _ _ facts.
Local Definition context_run:=NestedPassFacts.context _ _ _ _ _ _ _ facts.
Local Definition growth:=NestedConstructorConstruction.first_growth C M H env old mode fuel decl raw q out result.
Local Definition alignment:=NestedPassFacts.alignment _ _ _ _ _ _ _ facts.
Hypothesis shape:InductiveBlocks.blockShape sourceNp decl=Some raw.
Hypothesis installed:SourceInstalledInvariant.Holds C M H env old.
Hypothesis verified:verifiedChecks mode=true.
Local Abbreviation env2:=(InductiveBlocks.consBlockCtors(ctxNumParams ctx)(passCtors q)(passEnv q)).
Local Definition calls psi:=SourceInstalledInvariant.core C M H env old installed psi fuel mode verified.
Local Definition types psi ctor hc rho:=SourceServices.checked_type env old(CoreKnot.pureKnot mode fuel)calls ctor hc psi rho.
Lemma unique:NoDup(ctxNames ctx).
Proof. apply NestedStageReadings.names_unique. Qed.
Lemma index_fields:forall m ctor,nth_error cvs m=Some ctor->ids m=FormerCheckFacts.indices(ctxNumParams ctx)ctor.
Proof. intros m ctor member;cbn beta;rewrite(nth_error_nth _ _ InductiveBlocks.defaultCV member);reflexivity. Qed.
Local Abbreviation datum:=(NestedStoredDatum.datum C M H env old mode fuel decl raw q out result).
Lemma stored_fields:forall m j d,nth_error(data m)j=Some d->forall psi,
  StoredLfpDatum.fields datum psi m j=FlatTelescopeAccessibility.readFields(hiAt ctx 0)(NestedRootData.fields d).
Proof.
  intros m j d selected psi;change(nth j(SourceNestedBlockAccessibility.fields ctx data m)[]=FlatTelescopeAccessibility.readFields(hiAt ctx 0)(NestedRootData.fields d)).
  apply nth_error_nth;unfold SourceNestedBlockAccessibility.fields;rewrite nth_error_map,selected;reflexivity.
Qed.
Lemma stored_results:forall m j d,nth_error(data m)j=Some d->forall psi,
  StoredLfpDatum.resultIndices datum psi m j=map(readAt(hiAt ctx 0+NestedRootData.arity d))(getAppArgs(NestedRootData.result d)).
Proof.
  intros m j d selected psi;change(nth j(SourceNestedBlockAccessibility.results ctx data m)[]=map(readAt(hiAt ctx 0+NestedRootData.arity d))(getAppArgs(NestedRootData.result d))).
  apply nth_error_nth;unfold SourceNestedBlockAccessibility.results;rewrite nth_error_map,selected;reflexivity.
Qed.
Theorem canonical:forall m cs,m<StoredLfpDatum.members datum->nth_error(passCtors q)m=Some cs->
  forall j ctor nf,nth_error cs j=Some(ctor,nf)->
  StoredConstructorReading.Canonical C M H datum env2 m j ctor(ctxNumParams ctx)nf.
Proof.
  intros m cs inside row j ctor nf item.
  change(m<length(ctxNames ctx))in inside.
  destruct(NestedDataRows.forward _ _ _ _ _ alignment m cs row)as[ds[selectedRow aligned]].
  destruct(NestedDataRows.forward _ _ _ _ _ aligned j(ctor,nf)item)as[d[selected matched]].
  assert(inData:In d(data m)).
  { change(In d(nth m(NestedConstructorConstruction.data C M H env old mode fuel decl raw q out result)[])).
    rewrite(nth_error_nth _ _ [] selectedRow);eapply nth_error_In;exact selected. }
  assert(selectedData:nth_error(data m)j=Some d).
  { change(nth_error(nth m(NestedConstructorConstruction.data C M H env old mode fuel decl raw q out result)[])j=Some d).
    rewrite(nth_error_nth _ _ [] selectedRow);exact selected. }
  assert(levels:cv_lparams ctor=ctxLps ctx).
  { eapply NestedStoredResultFit.levels with(sourceNp:=sourceNp)(decl:=decl);try eassumption.
    apply in_concat;exists cs;split;eapply nth_error_In;[exact row|exact item]. }
  pose proof(NestedPassFacts.uniform _ _ _ _ _ _ _ facts)as uniform.
  destruct(SourcePassUniform.canonical ctx(passCtors q)uniform cs ctor nf
    (nth_error_In _ _ row)(nth_error_In _ _ item)levels)as[rawcrest[canonical noOwn]].
  exists rawcrest;split;[exact canonical|split;[exact noOwn|]].
  destruct matched as[source[count[uniqueLevels[crest[ty[sv[trees[infer[sort[walk rest]]]]]]]]]].
  cbn[fst snd]in source,count;rewrite source,levels,BlockHoleFacts.instantiateLevels_identity in crest.
  destruct(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run)as[_[_[_[paramsLen holesRun]]]].
  destruct(CanonicalCrestSyntax.canonical _ _ _ _ _ _
    (NestedStoredCtorContext.bindings C M H env old mode fuel decl raw q out result installed verified)crest)
    as[rawcrest'[canon closed]].
  rewrite paramsLen,<-levels,canonical in canon;inversion canon;subst rawcrest'.
  pose proof(NestedStoredFieldReading.annotation C M H env old mode fuel sourceNp decl raw q out result shape verified(fun _=>0)m d inData)as annotation.
  destruct(NestedTelescopeInputs.opened ops env1 ctx _ _ walk)as[vars[opened inputLen]].
  rewrite Nat.add_0_r in opened.
  pose proof(NestedPosShape.telescope ops env1 ctx
    (SourceNestedReading.normal_frame env1 first(fun _=>0)ops
      (NestedStoredFieldReading.normal C M H env old mode fuel decl raw q out result verified(fun _=>0)))_ _ walk)as sized.
  cbn[NestedPosShape.TelescopeOutput]in sized;rewrite Nat.add_0_r in sized.
  destruct(sized(proj1 annotation))as[frames[resFrame[kindsLen normalLen]]].
  intro psi;split.
  - exact(NestedStoredParameters.length_common C M H env old mode fuel decl raw q out result).
  - rewrite(stored_fields m j d selectedData psi);split.
    + rewrite FieldInvariants.ConstructorFieldInvariants.readFields_length;congruence.
    + exists(FlatTelescopeAccessibility.readFields(hiAt ctx 0)(map fvarTypeD vars)),
        (CanonicalHoleContext.types ctx holes);split.
      * rewrite(stored_results m j d selectedData psi).
        match goal with |- _ = ?rhs=>change(readAt(ctxNumParams ctx+length(ctxNames ctx))rawcrest=rhs)end.
        replace(ctxNumParams ctx+length(ctxNames ctx))with(hiAt ctx 0)by(unfold hiAt;lia).
        unfold readAt at 1;rewrite <-closed;
          match goal with |- _ = ?rhs=>change(readAt(hiAt ctx 0)(NestedRootData.crest d)=rhs)end.
        rewrite(CanonicalCrestSyntax.opened _ _ _ _ _ opened(SourceFramedReading.scope _ _(proj1 annotation))).
        f_equal.
        destruct(NestedStoredResultFit.returns C M H env old mode fuel sourceNp decl raw q out result shape m inside d inData)as[ann[head arity]].
        rewrite FlatPositivityMono.readAt_appFn,head.
        change(StoredLfpDatum.members datum)with(length(ctxNames ctx)).
        unfold readAt at 1;cbn[closeN];f_equal;f_equal;unfold hiAt;lia.
      * split.
        -- rewrite FieldInvariants.ConstructorFieldInvariants.readFields_length,length_map;congruence.
        -- split.
           ++ exact(NestedStoredHoleContext.hole_types C M H env old mode fuel decl raw q out result installed verified).
           ++ rewrite <-(NestedStoredHoleContext.context C M H env old mode fuel decl raw q out result installed verified psi).
              exact(NestedStoredCtorContext.domains C M H env old mode fuel sourceNp decl raw q out result shape verified psi m d inside inData vars _ opened).
Qed.
End ContextReading.
End NestedStoredCtorCanonical.
Print Assumptions NestedStoredCtorCanonical.canonical.
