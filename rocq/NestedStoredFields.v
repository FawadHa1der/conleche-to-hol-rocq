(** Stored constructor fields are well-denoted, graded types at every
    candidate tuple. Hence their concrete indexed operator maps tuple space. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Tuple Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockTail CoreKnot SourceClaims SourceKnot
  FormerCheckFacts AcceptedMotiveRange AcceptedIndexBounds AcceptedParameterIndexBounds AcceptedHoleContext
  NestedConstructorConstruction NestedStageReadings NestedStoredParameters NestedStoredDatum
  NestedPassFacts SourceInstalledInvariant SourceInstalledResolution SourceServices
  SourceRawTelescope StoredFieldsTyping StoredLfpDatum TupleTower HoleMono HoleFrame FlatTeleAcc
  NestedPosDeriv NestedRootData SourceNestedTelescope SourceNestedBlockAccessibility SourceFramedReading SourceConstructorAnnotations SourceConstructorSizing ConstructorStageConditions
  RecordedConstructorChecks AbsoluteFieldChecks SourceFlatBlockAccessibility FlatBlockAccess
  NestedStoredFieldReading StoredIndexedFrame SourceNormalFieldTyping IndexedCtor StoredIndexedDatum.
Import ListNotations.
Unset Implicit Arguments.
Module NestedStoredFields.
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
Local Abbreviation data:=(fun m=>nth m dss []).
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
Lemma frame:forall psi rho X,StoredLfpDatum.frame C M H datum psi rho X=
  MemberHoleFrames.frame C M H cval env1 psi(length(ctxNames ctx))(u psi)ids rho X.
Proof. intros;apply TupleExt;intro i;exact(StoredIndexedFrame.member C M H cval env1 psi _ _ _ rho X i). Qed.
Lemma reading:forall psi rho,StoredLfpDatum.ParameterSat C M H datum psi rho->forall X,
  Tuples.InTupleSpace C M(w psi)(length(ctxNames ctx))(MemberHoleFrames.indices C M H cval env1 psi(u psi)ids rho)X->
  forall m d,In d(data m)->SourceFramedReading.At env1 first psi
    (MemberHoleFrames.frame C M H cval env1 psi(length(ctxNames ctx))(u psi)ids rho X)(hiAt ctx 0)(NestedRootData.crest d).
Proof.
  intros psi rho sat X hx m d hd.
  assert(reading:SourceFramedReading.On env1 first psi
    (MemberHoleFrames.accRel C M H cval env1 psi(w psi)(length(ctxNames ctx))(u psi)ids rho)
    (hiAt ctx 0)(NestedRootData.crest d)).
  { eapply NestedStoredFieldReading.annotated with(sourceNp:=sourceNp)(decl:=decl);eassumption. }
  exact(proj1(proj2 reading _ _(MemberHoleFrames.accRel_refl C M H cval env1 psi(w psi)_ _ _ rho X hx))).
Qed.
Theorem graded:forall psi rho,StoredLfpDatum.ParameterSat C M H datum psi rho->w psi<>0->forall X,
  Tuples.InTupleSpace C M(w psi)(StoredLfpDatum.width datum)(StoredLfpDatum.indices C M H datum psi rho)X->forall m,m<StoredLfpDatum.width datum->
  forall j,j<StoredLfpDatum.constructorCount datum m->StoredLfpDatum.FieldsOk C M H datum(w psi)psi(StoredLfpDatum.frame C M H datum psi rho X)(StoredLfpDatum.fields datum psi m j).
Proof.
  intros psi rho sat positive X hx m hm j hj.
  change(j<length(SourceNestedBlockAccessibility.fields ctx data m))in hj.
  unfold SourceNestedBlockAccessibility.fields in hj;rewrite length_map in hj.
  set(d:=nth j(data m)NestedRootData.default).
  assert(hd:In d(data m))by(apply nth_In;exact hj).
  assert(selected:StoredLfpDatum.fields datum psi m j=(fun d=>FlatTelescopeAccessibility.readFields(hiAt ctx 0)(NestedRootData.fields d)) d).
  { change(nth j(map((fun d=>FlatTelescopeAccessibility.readFields(hiAt ctx 0)(NestedRootData.fields d)))(data m))[]=(fun d=>FlatTelescopeAccessibility.readFields(hiAt ctx 0)(NestedRootData.fields d)) d).
    rewrite nth_indep with(d':=(fun d=>FlatTelescopeAccessibility.readFields(hiAt ctx 0)(NestedRootData.fields d)) NestedRootData.default)by(rewrite length_map;exact hj).
    exact(map_nth(fun d=>FlatTelescopeAccessibility.readFields(hiAt ctx 0)(NestedRootData.fields d))(data m)NestedRootData.default j). }
  rewrite selected,frame;apply(StoredFieldsTyping.graded C M H datum).
  - destruct(NestedStoredFieldReading.checked C M H env old mode fuel sourceNp decl rawp q out result shape m hm d hd)
      as[unique'[crest[ty[sv[trees[infer'[sort'[walk rest]]]]]]]].
    pose proof(SourceNestedTelescope.good C M H env1 first psi ops ctx
      (SourceKnot.whnf_sound env1 first psi(CoreKnot.pureKnot mode fuel)
        (NestedConstructorConstruction.first_calls C M H env old mode fuel decl rawp q out result psi mode fuel verified))
      _ _ walk)as good.
    cbn[SourceNestedTelescope.GoodFields]in good;rewrite Nat.add_0_r in good.
    exact(good _ (reading psi rho sat X hx m d hd)).
  - eapply NestedStoredFieldReading.fields_bound with(sourceNp:=sourceNp)(decl:=decl);try eassumption.
    unfold SourceNestedBlockAccessibility.fields;apply in_map_iff;exists d;split;[reflexivity|exact hd].
Qed.
Theorem maps:forall psi rho,StoredLfpDatum.ParameterSat C M H datum psi rho->
  Tuples.MapsTuple C M(StoredLfpDatum.level datum psi)(StoredLfpDatum.width datum)(StoredLfpDatum.indices C M H datum psi rho)(StoredLfpDatum.operator datum psi rho).
Proof.
  intros psi rho sat.
  change(Tuples.MapsTuple C M(w psi)(length(ctxNames ctx))(StoredLfpDatum.indices C M H datum psi rho)
    (IndexedConstructors.operator C M H cval env1 psi(w psi)(u psi)(StoredLfpDatum.indices C M H datum psi rho)
      (StoredLfpDatum.frame C M H datum psi rho)(SourceNestedBlockAccessibility.fields ctx data)(SourceNestedBlockAccessibility.results ctx data))).
  apply(IndexedConstructors.operator_maps C M H).
  intros X hx m hm fs hin positive;apply In_nth_error in hin as[j row].
  assert(hj:j<StoredLfpDatum.constructorCount datum m).
  { change(j<length(SourceNestedBlockAccessibility.fields ctx data m));apply nth_error_Some;rewrite row;discriminate. }
  pose proof(StoredFieldsTyping.bound C M H datum _ _ _ _ positive(graded psi rho sat positive X hx m hm j hj))as hb.
  change(TupleTowers.BoundS C M(w psi)(TupleTowers.teleOfFields C M H cval env1 psi(StoredLfpDatum.frame C M H datum psi rho X)
    (nth j(SourceNestedBlockAccessibility.fields ctx data m)[])))in hb.
  rewrite(nth_error_nth _ _ [] row)in hb;exact hb.
Qed.
End Indices.
End NestedStoredFields.
Print Assumptions NestedStoredFields.maps.
