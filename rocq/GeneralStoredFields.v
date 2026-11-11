(** Stored constructor fields are well-denoted, graded types at every
    candidate tuple. Hence their concrete indexed operator maps tuple space. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Tuple Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockTail CoreKnot SourceClaims
  FormerCheckFacts AcceptedMotiveRange AcceptedIndexBounds AcceptedParameterIndexBounds AcceptedHoleContext
  GeneralBlockConstruction GeneralBlockReadings GeneralStoredParameters GeneralStoredDatum
  SourceFlatPassWitness SourceInstalledInvariant SourceInstalledResolution SourceServices
  SourceRawTelescope StoredFieldsTyping StoredLfpDatum TupleTower HoleMono HoleFrame FlatTeleAcc
  SourceFramedReading SourceConstructorAnnotations SourceConstructorSizing ConstructorStageConditions
  RecordedConstructorChecks AbsoluteFieldChecks SourceFlatBlockAccessibility FlatBlockAccess
  GeneralStoredFieldReading StoredIndexedFrame SourceNormalFieldTyping IndexedCtor StoredIndexedDatum.
Import ListNotations.
Unset Implicit Arguments.
Module GeneralStoredFields.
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
Lemma frame:forall psi rho X,D.frame C M H datum psi rho X=
  MemberHoleFrames.frame C M H cval env1 psi(length(ctxNames ctx))(u psi)ids rho X.
Proof. intros;apply TupleExt;intro i;exact(StoredIndexedFrame.member C M H cval env1 psi _ _ _ rho X i). Qed.
Lemma reading:forall psi rho,D.ParameterSat C M H datum psi rho->forall X,
  Tuples.InTupleSpace C M(w psi)(length(ctxNames ctx))(MemberHoleFrames.indices C M H cval env1 psi(u psi)ids rho)X->
  forall m d,In d(data m)->SourceFramedReading.At env1 first psi
    (MemberHoleFrames.frame C M H cval env1 psi(length(ctxNames ctx))(u psi)ids rho X)(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Proof.
  intros psi rho sat X hx m d hd.
  assert(reading:SourceFramedReading.On env1 first psi
    (MemberHoleFrames.accRel C M H cval env1 psi(w psi)(length(ctxNames ctx))(u psi)ids rho)
    (hiAt ctx 0)(FlatBlockAccessibility.datumCrest d)).
  { eapply GeneralStoredFieldReading.annotated with(sourceNp:=sourceNp)(decl:=decl);eassumption. }
  exact(proj1(proj2 reading _ _(MemberHoleFrames.accRel_refl C M H cval env1 psi(w psi)_ _ _ rho X hx))).
Qed.
Theorem graded:forall psi rho,D.ParameterSat C M H datum psi rho->w psi<>0->forall X,
  Tuples.InTupleSpace C M(w psi)(D.width datum)(D.indices C M H datum psi rho)X->forall m,m<D.width datum->
  forall j,j<D.constructorCount datum m->D.FieldsOk C M H datum(w psi)psi(D.frame C M H datum psi rho X)(D.fields datum psi m j).
Proof.
  intros psi rho sat positive X hx m hm j hj.
  change(j<length(FlatBlockAccessibility.fields ctx data m))in hj.
  unfold FlatBlockAccessibility.fields in hj;rewrite length_map in hj.
  set(d:=nth j(data m)FlatBlockAccessibility.defaultDatum).
  assert(hd:In d(data m))by(apply nth_In;exact hj).
  assert(selected:D.fields datum psi m j=FlatBlockAccessibility.normalFields ctx d).
  { change(nth j(map(FlatBlockAccessibility.normalFields ctx)(data m))[]=FlatBlockAccessibility.normalFields ctx d).
    rewrite nth_indep with(d':=FlatBlockAccessibility.normalFields ctx FlatBlockAccessibility.defaultDatum)by(rewrite length_map;exact hj).
    rewrite map_nth;reflexivity. }
  rewrite selected,frame;apply(StoredFieldsTyping.graded C M H datum).
  - destruct(GeneralBlockReadings.checked C M H env old mode fuel rawp q out result m hm d hd)as[walk guards].
    exact(SourceNormalFieldTyping.good env1 first psi ops(normal psi)ctx[]_ _ _ _ _ _ _ walk _ (reading psi rho sat X hx m d hd)).
  - eapply GeneralStoredFieldReading.fields_bound with(sourceNp:=sourceNp)(decl:=decl);try eassumption.
    unfold FlatBlockAccessibility.fields;apply in_map;exact hd.
Qed.
Theorem maps:forall psi rho,D.ParameterSat C M H datum psi rho->
  Tuples.MapsTuple C M(D.level datum psi)(D.width datum)(D.indices C M H datum psi rho)(D.operator datum psi rho).
Proof.
  intros psi rho sat.
  change(Tuples.MapsTuple C M(w psi)(length(ctxNames ctx))(D.indices C M H datum psi rho)
    (IndexedConstructors.operator C M H cval env1 psi(w psi)(u psi)(D.indices C M H datum psi rho)
      (D.frame C M H datum psi rho)(FlatBlockAccessibility.fields ctx data)(FlatBlockAccessibility.results ctx data))).
  apply(IndexedConstructors.operator_maps C M H).
  intros X hx m hm fs hin positive;apply In_nth_error in hin as[j row].
  assert(hj:j<D.constructorCount datum m).
  { change(j<length(FlatBlockAccessibility.fields ctx data m));apply nth_error_Some;rewrite row;discriminate. }
  pose proof(StoredFieldsTyping.bound C M H datum _ _ _ _ positive(graded psi rho sat positive X hx m hm j hj))as hb.
  change(TupleTowers.BoundS C M(w psi)(TupleTowers.teleOfFields C M H cval env1 psi(D.frame C M H datum psi rho X)
    (nth j(FlatBlockAccessibility.fields ctx data m)[])))in hb.
  rewrite(nth_error_nth _ _ [] row)in hb;exact hb.
Qed.
End Indices.
End GeneralStoredFields.
Print Assumptions GeneralStoredFields.maps.
