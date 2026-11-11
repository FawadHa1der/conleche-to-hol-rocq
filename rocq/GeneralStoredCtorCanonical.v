(** Construct the complete canonical telescope clause of each stored
    constructor directly from its accepted source checks and retained walk. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics OpenTyping
  BlockParts BlockInstall BlockPositivity BlockRecursor BlockTail CoreKnot FormerCheckFacts
  GeneralBlockConstruction GeneralBlockReadings GeneralStoredDatum GeneralStoredParameters
  SourceFlatPassWitness SourceInstalledInvariant SourceServices SourceClaims
  SourceVariableBindings SourceOpenBindings AcceptedCrestGrading AcceptedCrestContext
  ParameterContextBridge SourceFramedReading SourceFieldAccessibility FlatTeleAcc NormalTeleAcc
  FlatBlockAccess RecordedConstructorChecks ConstructorStageConditions
  GeneralStoredCtorContext GeneralStoredHoleContext CanonicalHoleContext CanonicalCrestSyntax
  StoredConstructorReading StoredLfpDatum SourcePassUniform BlockHoleFacts
  CtorDataExtraction ConstructorBatchFacts GeneralStoredResultFit FieldWalkFacts FieldInvariants FlatPosMono.
Import ListNotations.
Unset Implicit Arguments.
Module GeneralStoredCtorCanonical.
Import BlockInstallation BlockPositivity UniformBlockInstall OpenTyping.
Section ContextReading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(mode:CheckMode)(fuel sourceNp:nat)(decl:list ConstantInfo)
  (raw:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env).
Local Abbreviation ops:=(CoreKnot.opsAt mode fuel).
Variable result:GeneralBlockConstruction.Result C M H env old ops raw q out.
Local Abbreviation ctx:=(GeneralBlockConstruction.context C M H env old ops raw q out result).
Local Abbreviation holes:=(GeneralBlockConstruction.holes C M H env old ops raw q out result).
Local Abbreviation first:=(GeneralBlockConstruction.first C M H env old ops raw q out result).
Local Abbreviation env1:=(passEnv q).
Local Abbreviation cv:=(em_cval first).
Local Abbreviation cvs:=(passFormers q).
Local Abbreviation p:=(passShape q).
Local Abbreviation data:=(fun m=>nth m(GeneralBlockConstruction.data C M H env old ops raw q out result)[]).
Local Abbreviation ids:=(fun m=>FormerCheckFacts.indices(ctxNumParams ctx)(nth m cvs InductiveBlocks.defaultCV)).
Local Definition facts:=GeneralBlockConstruction.source C M H env old ops raw q out result.
Local Definition block_run:=SourceFlatPassWitness.formers _ _ _ _ _ _ _ _ facts.
Local Definition context_run:=SourceFlatPassWitness.context _ _ _ _ _ _ _ _ facts.
Local Definition growth:=GeneralBlockConstruction.first_growth C M H env old ops raw q out result.
Local Definition alignment:=SourceFlatPassWitness.alignment _ _ _ _ _ _ _ _ facts.
Hypothesis shape:InductiveBlocks.blockShape sourceNp decl=Some raw.
Hypothesis installed:SourceInstalledInvariant.Holds C M H env old.
Hypothesis verified:verifiedChecks mode=true.
Hypothesis accepted:checkBlock ops env decl raw=ret out.
Local Definition calls psi:=SourceInstalledInvariant.core C M H env old installed psi fuel mode verified.
Local Definition types psi ctor hc rho:=SourceServices.checked_type env old(CoreKnot.pureKnot mode fuel)calls ctor hc psi rho.
Lemma unique:NoDup(ctxNames ctx).
Proof. eapply GeneralBlockReadings.names_unique with(decl:=decl);eassumption. Qed.
Lemma index_fields:forall m ctor,nth_error cvs m=Some ctor->ids m=FormerCheckFacts.indices(ctxNumParams ctx)ctor.
Proof. intros m ctor member;cbn beta;rewrite(nth_error_nth _ _ InductiveBlocks.defaultCV member);reflexivity. Qed.
Local Abbreviation datum:=(GeneralStoredDatum.datum C M H env old mode fuel raw q out result).
Lemma stored_fields:forall m j d,nth_error(data m)j=Some d->forall psi,
  StoredLfpDatum.fields datum psi m j=FlatBlockAccessibility.normalFields ctx d.
Proof.
  intros m j d selected psi;change(nth j(FlatBlockAccessibility.fields ctx data m)[]=FlatBlockAccessibility.normalFields ctx d).
  apply nth_error_nth;unfold FlatBlockAccessibility.fields;rewrite nth_error_map,selected;reflexivity.
Qed.
Lemma stored_results:forall m j d,nth_error(data m)j=Some d->forall psi,
  StoredLfpDatum.resultIndices datum psi m j=FlatBlockAccessibility.resultIndices ctx d.
Proof.
  intros m j d selected psi;change(nth j(FlatBlockAccessibility.results ctx data m)[]=FlatBlockAccessibility.resultIndices ctx d).
  apply nth_error_nth;unfold FlatBlockAccessibility.results;rewrite nth_error_map,selected;reflexivity.
Qed.
Theorem canonical:forall m cs,m<StoredLfpDatum.members datum->nth_error(passCtors q)m=Some cs->
  forall j ctor nf,nth_error cs j=Some(ctor,nf)->
  StoredConstructorReading.Canonical C M H datum out m j ctor(ctxNumParams ctx)nf.
Proof.
  intros m cs inside row j ctor nf item.
  change(m<length(ctxNames ctx))in inside.
  pose proof(ConstructorBatchFacts.group_matches _ _ _ _ _ _ _ alignment m cs row)as aligned.
  destruct(ConstructorDataExtraction.triple_nth _ _ _ _ _ _ _ aligned j(ctor,nf)item)
    as[recorded[d[entry[selected matched]]]].
  assert(inData:In d(data m))by(eapply nth_error_In;exact selected).
  assert(levels:cv_lparams ctor=ctxLps ctx).
  { eapply GeneralBlockReadings.levels with(sourceNp:=sourceNp)(decl:=decl);try eassumption.
    apply in_concat;exists cs;split;eapply nth_error_In;[exact row|exact item]. }
  pose proof(SourcePassUniform.block _ _ _ _ _ _ _ _ facts decl out accepted)as uniform.
  destruct(SourcePassUniform.canonical ctx(passCtors q)uniform cs ctor nf
    (nth_error_In _ _ row)(nth_error_In _ _ item)levels)as[rawcrest[canonical noOwn]].
  exists rawcrest;split;[exact canonical|split;[exact noOwn|]].
  destruct matched as[checked[count[output[ty[sort[crest rest]]]]]].
  cbn[fst snd]in crest,count;rewrite levels,BlockHoleFacts.instantiateLevels_identity in crest.
  destruct(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run)as[_[_[_[paramsLen holesRun]]]].
  destruct(CanonicalCrestSyntax.canonical _ _ _ _ _ _
    (GeneralStoredCtorContext.bindings C M H env old mode fuel decl raw q out result installed verified accepted)crest)
    as[rawcrest'[canon closed]].
  rewrite paramsLen,<-levels,canonical in canon;inversion canon;subst rawcrest'.
  pose proof(proj1 checked)as walk.
  destruct(ConstructorFieldWalk.fieldsD_lengths _ _ _ _ _ _ _ _ _ _ _ walk)as[_[inputLen normalLen]].
  intro psi;split.
  - exact(GeneralStoredParameters.length_common C M H env old mode fuel raw q out result).
  - rewrite(stored_fields m j d selected psi);split.
    + unfold FlatBlockAccessibility.normalFields;rewrite FieldInvariants.ConstructorFieldInvariants.readFields_length;congruence.
    + exists(FlatTelescopeAccessibility.readFields(hiAt ctx 0)(FlatBlockAccessibility.datumInputs d)),
        (CanonicalHoleContext.types ctx holes);split.
      * rewrite(stored_results m j d selected psi).
        match goal with |- _ = ?rhs=>change(readAt(ctxNumParams ctx+length(ctxNames ctx))rawcrest=rhs)end.
        replace(ctxNumParams ctx+length(ctxNames ctx))with(hiAt ctx 0)by(unfold hiAt;lia).
        unfold readAt at 1;rewrite <-closed;
          match goal with |- _ = ?rhs=>change(readAt(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d)=rhs)end.
        rewrite(CanonicalCrestSyntax.fields _ _ _ _ _ _ _ _ _ _ _ walk
          (SourceFramedReading.scope _ _ (proj1(GeneralStoredCtorContext.framed C M H env old mode fuel sourceNp decl raw q out result shape installed verified accepted psi m d inData)))).
        f_equal.
        destruct(GeneralStoredResultFit.returns C M H env old mode fuel sourceNp decl raw q out result shape accepted m inside d inData)as[annotation[head arity]].
        rewrite FlatPositivityMono.readAt_appFn,head;unfold FlatBlockAccessibility.resultIndices.
        change(StoredLfpDatum.members datum)with(length(ctxNames ctx)).
        unfold readAt at 1;cbn[closeN];f_equal;f_equal;unfold hiAt;lia.
      * split.
        -- rewrite FieldInvariants.ConstructorFieldInvariants.readFields_length;congruence.
        -- split.
           ++ exact(GeneralStoredHoleContext.hole_types C M H env old mode fuel decl raw q out result installed verified accepted).
           ++ rewrite <-(GeneralStoredHoleContext.context C M H env old mode fuel raw q out result installed verified psi).
              exact(GeneralStoredCtorContext.domains C M H env old mode fuel sourceNp decl raw q out result shape installed verified accepted psi m d inside inData).
Qed.
End ContextReading.
End GeneralStoredCtorCanonical.
Print Assumptions GeneralStoredCtorCanonical.canonical.
