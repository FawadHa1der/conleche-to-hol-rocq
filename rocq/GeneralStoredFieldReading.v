(** Accepted constructor records and their actual source checks supply
    typed crest readings and field bounds at every stored parameter context. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Tuple Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockTail CoreKnot SourceClaims
  FormerCheckFacts AcceptedMotiveRange AcceptedIndexBounds AcceptedParameterIndexBounds AcceptedHoleContext
  GeneralBlockConstruction GeneralBlockReadings GeneralStoredParameters GeneralStoredDatum
  SourceFlatPassWitness SourceInstalledInvariant SourceInstalledResolution SourceServices
  SourceRawTelescope StoredFieldsTyping StoredLfpDatum TupleTower HoleMono HoleFrame FlatTeleAcc
  SourceFramedReading SourceConstructorAnnotations SourceConstructorSizing ConstructorStageConditions
  RecordedConstructorChecks AbsoluteFieldChecks SourceFlatBlockAccessibility FlatBlockAccess.
Import ListNotations.
Unset Implicit Arguments.
Module GeneralStoredFieldReading.
Import BlockInstallation BlockPositivity UniformBlockInstall.
Module D:=StoredLfpDatum.
Section Indices.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(mode:CheckMode)(fuel sourceNp:nat)(decl:list ConstantInfo)
  (rawp:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env).
Local Abbreviation ops:=(CoreKnot.opsAt mode fuel).
Variable result:GeneralBlockConstruction.Result C M H env old ops rawp q out.
Local Abbreviation ctx:=(GeneralBlockConstruction.context C M H env old ops rawp q out result).
Local Abbreviation holes:=(GeneralBlockConstruction.holes C M H env old ops rawp q out result).
Local Abbreviation first:=(GeneralBlockConstruction.first C M H env old ops rawp q out result).
Local Abbreviation rows:=(GeneralBlockConstruction.index_rows C M H env old ops rawp q out result).
Local Abbreviation cval:=(em_cval first).
Local Abbreviation env1:=(passEnv q).
Local Abbreviation p:=(passShape q).
Local Abbreviation cvs:=(passFormers q).
Local Abbreviation isRec:=(InductiveBlocks.blockRawRec rawp).
Local Abbreviation ids:=(fun m=>FormerCheckFacts.indices(ctxNumParams ctx)(nth m cvs InductiveBlocks.defaultCV)).
Local Abbreviation datum:=(GeneralStoredDatum.datum C M H env old mode fuel rawp q out result).
Local Definition facts:=GeneralBlockConstruction.source C M H env old ops rawp q out result.
Local Definition block_run:=SourceFlatPassWitness.formers _ _ _ _ _ _ _ _ facts.
Local Definition context_run:=SourceFlatPassWitness.context _ _ _ _ _ _ _ _ facts.
Local Abbreviation outs:=(GeneralBlockConstruction.outputs C M H env old ops rawp q out result).
Local Abbreviation dss:=(GeneralBlockConstruction.data C M H env old ops rawp q out result).
Local Abbreviation data:=(fun m=>nth m dss []).
Local Abbreviation ctors:=(passCtors q).
Local Abbreviation sortss:=(fun m=>nth m(passSorts q)[]).
Local Abbreviation w psi:=(Level_eval psi(ctxSort ctx)).
Local Abbreviation u psi:=(fun m=>Level_eval psi(AcceptedIndexBounds.level ctx rows m)).
Local Definition alignment:=SourceFlatPassWitness.alignment _ _ _ _ _ _ _ _ facts.
Local Definition abs_run:=SourceFlatPassWitness.absolute _ _ _ _ _ _ _ _ facts.
Local Definition infer:=GeneralBlockConstruction.infer_first C M H env old ops rawp q out result.
Local Definition sort:=GeneralBlockConstruction.sort_first C M H env old ops rawp q out result.
Local Definition normal:=GeneralBlockConstruction.normal_first C M H env old ops rawp q out result.
Local Definition growth:=GeneralBlockConstruction.first_growth C M H env old ops rawp q out result.
Hypothesis shape:InductiveBlocks.blockShape sourceNp decl=Some rawp.
Hypothesis installed:SourceInstalledInvariant.Holds C M H env old.
Hypothesis verified:verifiedChecks mode=true.
Hypothesis accepted:checkBlock ops env decl rawp=ret out.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g).
Local Definition calls psi:=SourceInstalledInvariant.core C M H env old installed psi fuel mode verified.
Local Definition types psi cv hc rho:=SourceServices.checked_type env old(CoreKnot.pureKnot mode fuel)calls cv hc psi rho.
Lemma unique:NoDup(ctxNames ctx).
Proof. eapply GeneralBlockReadings.names_unique with(decl:=decl);eassumption. Qed.
Lemma index_fields:forall m cv,nth_error cvs m=Some cv->ids m=FormerCheckFacts.indices(ctxNumParams ctx)cv.
Proof. intros m cv member;cbn beta;rewrite(nth_error_nth _ _ InductiveBlocks.defaultCV member);reflexivity. Qed.
Local Definition ctor_runs:=GeneralBlockReadings.ctor_runs C M H env old mode fuel rawp q out result.
Local Definition levels:=GeneralBlockReadings.levels C M H env old mode fuel sourceNp decl rawp q out result shape.
Theorem annotated:forall psi rho,D.ParameterSat C M H datum psi rho->forall m d,In d(data m)->
  SourceFramedReading.On env1 first psi(MemberHoleFrames.accRel C M H cval env1 psi(w psi)(length(ctxNames ctx))(u psi)ids rho)
    (hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Proof.
  intros psi rho sat m d hd.
  destruct(GeneralStoredParameters.reconstruct C M H env old mode fuel rawp q out result installed verified psi rho sat)
    as[values[base[len[agree fits]]]].
  pose proof(TupleExt _ _ agree)as equal;rewrite <-equal.
  destruct(RecordedConstructorChecks.datum _ _ _ _ _ _ _ alignment m d hd)
    as[cs[os[j[cv[nf[recorded[hc[ho[hj[hout hdata]]]]]]]]]].
  destruct(ConstructorStageConditions.checked env1 ops cvs ctx ids ctors sortss
    (InductiveBlocks.bs_isProp p)(InductiveBlocks.bs_large p)ctor_runs levels m cs j cv nf hc hj)as[hcheck hl].
  eapply SourceConstructorAnnotations.datum with(env0:=env)(model0:=old)(ops:=ops)(rawp:=rawp)(p:=p)
    (isRec:=isRec)(cvs:=cvs)(holes:=holes)(base:=base)(ctor:=cv)(nf:=nf)(recorded:=recorded)(values:=values).
  all:first[eassumption|exact block_run|exact context_run|exact unique|exact growth|exact(types psi)|exact index_fields|
    exact(infer psi)|exact(sort psi)].
Qed.
Theorem sized:forall psi rho,D.ParameterSat C M H datum psi rho->forall m d,In d(data m)->
  FlatTelescopeAccessibility.FieldsBoundOn C M H cval env1 psi(w psi)
    (MemberHoleFrames.accRel C M H cval env1 psi(w psi)(length(ctxNames ctx))(u psi)ids rho)
    (FlatTelescopeAccessibility.readFields(hiAt ctx 0)(FlatBlockAccessibility.datumInputs d)).
Proof.
  intros psi rho sat m d hd.
  destruct(GeneralStoredParameters.reconstruct C M H env old mode fuel rawp q out result installed verified psi rho sat)
    as[values[base[len[agree fits]]]].
  pose proof(TupleExt _ _ agree)as equal;rewrite <-equal.
  destruct(RecordedConstructorChecks.datum _ _ _ _ _ _ _ alignment m d hd)
    as[cs[os[j[cv[nf[recorded[hc[ho[hj[hout hdata]]]]]]]]]].
  destruct(ConstructorStageConditions.checked env1 ops cvs ctx ids ctors sortss
    (InductiveBlocks.bs_isProp p)(InductiveBlocks.bs_large p)ctor_runs levels m cs j cv nf hc hj)as[hcheck hl].
  pose proof(AbsoluteFieldChecks.group _ _ _ _ _ abs_run m cs os hc ho)as habs.
  eapply SourceConstructorSizing.datum_sized with(env0:=env)(model0:=old)(ops:=ops)(rawp:=rawp)(p:=p)
    (isRec:=isRec)(cvs:=cvs)(holes:=holes)(base:=base)(cs:=cs)(os:=os)(j:=j)(ctor:=cv)(nf:=nf)(recorded:=recorded)(values:=values).
  all:first[eassumption|exact block_run|exact context_run|exact unique|exact growth|exact(types psi)|exact index_fields|
    exact(infer psi)|exact(sort psi)|exact(normal psi)].
Qed.
Theorem fields_bound:forall psi rho,D.ParameterSat C M H datum psi rho->forall X,
  Tuples.InTupleSpace C M(w psi)(length(ctxNames ctx))(MemberHoleFrames.indices C M H cval env1 psi(u psi)ids rho)X->
  forall m,m<length(ctxNames ctx)->forall fs,In fs(FlatBlockAccessibility.fields ctx data m)->w psi<>0->
  TupleTowers.BoundS C M(w psi)(TupleTowers.teleOfFields C M H cval env1 psi
    (MemberHoleFrames.frame C M H cval env1 psi(length(ctxNames ctx))(u psi)ids rho X)fs).
Proof.
  intros psi rho sat.
  apply(SourceFlatBlockAccessibility.accepted_fields_bound C M H env1 first psi ops ctx(w psi)(u psi)ids rho data(normal psi)).
  - intros m hm d hd;exact(GeneralBlockReadings.checked C M H env old mode fuel rawp q out result m hm d hd).
  - intros m hm d hd;exact(annotated psi rho sat m d hd).
  - intros m hm d hd;exact(sized psi rho sat m d hd).
Qed.
End Indices.
End GeneralStoredFieldReading.
Print Assumptions GeneralStoredFieldReading.fields_bound.
