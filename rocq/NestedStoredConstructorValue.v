(** The final named constructor has exactly the stored tagged injection
    on every fitting parameter and payload spine. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Tuple Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockTail CoreKnot SourceClaims
  FormerCheckFacts AcceptedMotiveRange AcceptedIndexBounds AcceptedParameterIndexBounds AcceptedHoleContext
  NestedConstructorConstruction NestedStageReadings NestedStoredParameters NestedStoredDatum
  NestedPassFacts SourceInstalledInvariant SourceInstalledResolution SourceServices
  SourceRawTelescope StoredFieldsTyping StoredLfpDatum TupleTower HoleMono HoleFrame FlatTeleAcc
  SourceKnot NestedRootData NestedSemanticData NestedDataRows SourceNestedBlockAccessibility NestedStoredResultFit SourceFramedReading SourceConstructorAnnotations SourceConstructorSizing ConstructorStageConditions
  RecordedConstructorChecks AbsoluteFieldChecks SourceFlatBlockAccessibility FlatBlockAccess
  NestedStoredFieldReading StoredIndexedFrame SourceNormalFieldTyping IndexedCtor StoredIndexedDatum
  NestedStoredFields SourceCandidateIndexFit AcceptedCtorReturn ConstructorGroupFacts ConstructorBatchFacts
  NestedStoredScopes BoundedTelescopeFrames BoundedBlockFrames StoredIndexedCarrier CurriedFormerInstall CurriedConstructorInstall
  NestedStoredValueFrames NestedStoredConstructorParams SourceModelExtension SpineModel FlatBlockValues CtorReturn CtorDataExtraction.
Import ListNotations.
Unset Implicit Arguments.
Module NestedStoredConstructorValue.
Import BlockInstallation BlockPositivity UniformBlockInstall.
Section Indices.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(mode:CheckMode)(fuel sourceNp:nat)(decl:list ConstantInfo)
  (rawp:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env).
Local Abbreviation ops:=(CoreKnot.opsAt mode fuel).
Variable result:NestedConstructorConstruction.Result C M H env old mode fuel decl rawp q out.
Local Abbreviation ctx:=(NestedConstructorConstruction.context C M H env old mode fuel decl rawp q out result).
Local Abbreviation holes:=(NestedConstructorConstruction.holes C M H env old mode fuel decl rawp q out result).
Local Abbreviation first:=(NestedConstructorConstruction.first C M H env old mode fuel decl rawp q out result).
Local Abbreviation rows:=(NestedConstructorConstruction.index_rows C M H env old mode fuel decl rawp q out result).
Local Abbreviation cval:=(em_cval first).
Local Abbreviation env1:=(passEnv q).
Local Abbreviation p:=(passShape q).
Local Abbreviation cvs:=(passFormers q).
Local Abbreviation isRec:=(InductiveBlocks.blockRawRec rawp).
Local Abbreviation ids:=(fun m=>FormerCheckFacts.indices(ctxNumParams ctx)(nth m cvs InductiveBlocks.defaultCV)).
Local Abbreviation datum:=(NestedStoredDatum.datum C M H env old mode fuel decl rawp q out result).
Local Definition facts:=NestedConstructorConstruction.source C M H env old mode fuel decl rawp q out result.
Local Definition block_run:=NestedPassFacts.formers _ _ _ _ _ _ _ facts.
Local Definition context_run:=NestedPassFacts.context _ _ _ _ _ _ _ facts.
Local Abbreviation dss:=(NestedConstructorConstruction.data C M H env old mode fuel decl rawp q out result).
Local Abbreviation data:=(NestedSemanticData.table dss).
Local Abbreviation ctors:=(passCtors q).
Local Abbreviation sortss:=(fun m=>nth m(passSorts q)[]).
Local Abbreviation w psi:=(Level_eval psi(ctxSort ctx)).
Local Abbreviation u psi:=(fun m=>Level_eval psi(AcceptedIndexBounds.level ctx rows m)).
Local Definition alignment:=NestedPassFacts.alignment _ _ _ _ _ _ _ facts.
Local Definition abs_run:=NestedPassFacts.absolute _ _ _ _ _ _ _ facts.
Local Definition growth:=NestedConstructorConstruction.first_growth C M H env old mode fuel decl rawp q out result.
Hypothesis shape:InductiveBlocks.blockShape sourceNp decl=Some rawp.
Hypothesis installed:SourceInstalledInvariant.Holds C M H env old.
Hypothesis verified:verifiedChecks mode=true.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g).
Local Definition calls psi:=SourceInstalledInvariant.core C M H env old installed psi fuel mode verified.
Local Definition types psi cv hc rho:=SourceServices.checked_type env old(CoreKnot.pureKnot mode fuel)calls cv hc psi rho.
Lemma unique:NoDup(ctxNames ctx).
Proof. apply NestedStageReadings.names_unique. Qed.
Lemma index_fields:forall m cv,nth_error cvs m=Some cv->ids m=FormerCheckFacts.indices(ctxNumParams ctx)cv.
Proof. intros m cv member;cbn beta;rewrite(nth_error_nth _ _ InductiveBlocks.defaultCV member);reflexivity. Qed.
Local Abbreviation base:=(fun _:nat=>P.empty C M).
Local Abbreviation final:=(NestedConstructorConstruction.middle C M H env old mode fuel decl rawp q out result).
Lemma selected:forall m j,j<StoredLfpDatum.constructorCount datum m->exists cs cv nf,
  nth_error ctors m=Some cs /\nth_error cs j=Some(cv,nf) /\StoredLfpDatum.constructorName datum m j=cv_name cv.
Proof.
  intros m j hj;change(j<length(SourceNestedBlockAccessibility.fields ctx(fun m=>nth m dss[])m))in hj.
  unfold SourceNestedBlockAccessibility.fields in hj;rewrite length_map in hj.
  assert(group:nth_error dss m=Some(nth m dss[])).
  { destruct(nth_error dss m)as[ds|]eqn:hd.
    - rewrite(nth_error_nth _ _ [] hd);reflexivity.
    - apply nth_error_None in hd;rewrite nth_overflow in hj by exact hd;cbn in hj;lia. }
  destruct(NestedDataRows.nth_pair _ _ _ _ _ alignment m _ group)as[cs[hc aligned]].
  assert(row:nth_error(nth m dss[])j=Some(nth j(nth m dss[])NestedRootData.default))by(apply nth_error_nth';exact hj).
  destruct(NestedDataRows.nth_pair _ _ _ _ _ aligned j _ row)as[[cv nf][hr matching]].
  exists cs,cv,nf;split;[exact hc|split;[exact hr|]].
  change(cv_name(fst(nth j(nth m ctors[])(InductiveBlocks.defaultCV,0)))=cv_name cv).
  rewrite(nth_error_nth _ _ [] hc),(nth_error_nth _ _ (InductiveBlocks.defaultCV,0)hr);reflexivity.
Qed.
Theorem value:forall m,m<StoredLfpDatum.width datum->forall j psi rho ps fs t,
  HoleMonotonicity.SpineFit cval env1 psi rho(StoredLfpDatum.params datum psi)ps->
  P.mem C t(StoredLfpDatum.indices C M H datum psi(HoleMonotonicity.consList ps rho)m)->
  StoredLfpDatum.Fits C M H datum psi(HoleMonotonicity.consList ps rho)(StoredLfpDatum.carrier C M H datum psi(HoleMonotonicity.consList ps rho))t m j fs->
  SpineModel.apps(em_cval final(StoredLfpDatum.constructorName datum m j)psi)(ps++fs)=StoredLfpDatum.injection datum psi m j fs.
Proof.
  intros m hm j psi rho ps fs t hp ht[hj[hfs guard]].
  destruct(selected m j hj)as[cs[cv[nf[hc[hr name]]]]].
  assert(hps:HoleMonotonicity.SpineFit cval env1 psi base(StoredLfpDatum.params datum psi)ps).
  { eapply NestedStoredValueFrames.parameters;eassumption. }
  assert(ctorfit:HoleMonotonicity.SpineFit cval env1 psi base(FormerCheckFacts.parameters(ctxNumParams ctx)cv)ps).
  { eapply NestedStoredConstructorParams.fitted;eassumption. }
  assert(len:length ps=ctxNumParams ctx).
  { rewrite(ConstructorReturnReading.spineFit_length V ST cval env1 psi _ _ _ hp).
    exact(NestedStoredParameters.length_common C M H env old mode fuel decl rawp q out result). }
  assert(agree:BoundedTelescopeFrames.Agree(ctxNumParams ctx)(HoleMonotonicity.consList ps rho)(HoleMonotonicity.consList ps base)).
  { rewrite <-len;replace(length ps)with(0+length ps)by lia;apply BoundedTelescopeFrames.cons_agree;intros i h;lia. }
  assert(frameAgree:BoundedTelescopeFrames.Agree(ctxNumParams ctx+length(ctxNames ctx))
    (StoredLfpDatum.frame C M H datum psi(HoleMonotonicity.consList ps rho)(StoredLfpDatum.carrier C M H datum psi(HoleMonotonicity.consList ps rho)))
    (CurriedConstructorInstallation.frameAt C M H cval env1 psi ctx(w psi)(u psi)ids data(HoleMonotonicity.consList ps base))).
  { eapply NestedStoredValueFrames.frames with(sourceNp:=sourceNp)(decl:=decl);eassumption. }
  assert(fieldBound:BoundedTelescopeFrames.Bounded(ctxNumParams ctx+length(ctxNames ctx))(StoredLfpDatum.fields datum psi m j)).
  { eapply NestedStoredScopes.fields with(sourceNp:=sourceNp)(decl:=decl);try eassumption.
    change(In(nth j(SourceNestedBlockAccessibility.fields ctx(fun m=>nth m dss[])m)[])(SourceNestedBlockAccessibility.fields ctx(fun m=>nth m dss[])m));apply nth_In;exact hj. }
  assert(fieldfit:HoleMonotonicity.SpineFit cval env1 psi
    (CurriedConstructorInstallation.frameAt C M H cval env1 psi ctx(w psi)(u psi)ids data(HoleMonotonicity.consList ps base))
    (StoredLfpDatum.fields datum psi m j)fs).
  { exact(proj1(BoundedTelescopeFrames.fitted C M H cval env1 psi _ (ctxNumParams ctx+length(ctxNames ctx)) fieldBound _ _ frameAgree fs)hfs). }
  destruct(NestedConstructorConstruction.constructor_values C M H env old mode fuel decl rawp q out result m cs hc j cv nf hr)as[found assigned].
  rewrite name,assigned.
  rewrite SpineModel.apps_append.
  etransitivity;[exact(f_equal(fun value=>SpineModel.apps value fs)
    (CurriedConstructorInstallation.curried_app C M H cval env1 psi ctx(w psi)(u psi)ids data base
      (FormerCheckFacts.parameters(ctxNumParams ctx)cv)m j ps ctorfit))|].
  apply(AcceptedInductiveValues.constructor_app C M H cval env1 psi ctx(w psi)(u psi)ids(HoleMonotonicity.consList ps base)data);rewrite NestedSemanticData.fields;exact fieldfit.
Qed.
End Indices.
End NestedStoredConstructorValue.
Print Assumptions NestedStoredConstructorValue.value.
