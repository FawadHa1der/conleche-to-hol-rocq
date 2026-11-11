(** The executed former and constructor checks bound all stored expressions
    by their parameter, member-hole and preceding-field contexts. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Tuple Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockTail CoreKnot SourceClaims
  FormerCheckFacts AcceptedMotiveRange AcceptedIndexBounds AcceptedParameterIndexBounds AcceptedHoleContext
  NestedConstructorConstruction NestedStageReadings NestedStoredParameters NestedStoredDatum
  NestedPassFacts SourceInstalledInvariant SourceInstalledResolution SourceServices
  SourceRawTelescope StoredFieldsTyping StoredLfpDatum TupleTower HoleMono HoleFrame FlatTeleAcc
  SourceKnot OpenTyping U4Slots NestedPosDeriv NestedPosShape SourceNestedReading NestedRootData SourceNestedBlockAccessibility SourceFramedReading SourceConstructorAnnotations SourceConstructorSizing ConstructorStageConditions
  RecordedConstructorChecks AbsoluteFieldChecks SourceFlatBlockAccessibility FlatBlockAccess
  NestedStoredFieldReading StoredIndexedFrame SourceNormalFieldTyping IndexedCtor StoredIndexedDatum
  NestedStoredFields SourceCandidateIndexFit AcceptedCtorReturn ConstructorGroupFacts ConstructorBatchFacts
  BoundedTelescopeFrames BoundedReadFields SourceFieldInvariants FieldInvariants FieldWalkFacts SourceFrame.
Import ListNotations.
Unset Implicit Arguments.
Module NestedStoredScopes.
Import BlockInstallation BlockPositivity UniformBlockInstall OpenTyping.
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
Lemma former:forall m,m<length(ctxNames ctx)->
  BoundedTelescopeFrames.Bounded 0(AcceptedMotiveRange.parameters cvs ctx m) /\
  BoundedTelescopeFrames.Bounded(ctxNumParams ctx)(ids m).
Proof.
  intros m hm.
  pose proof(NestedStageReadings.names C M H env old mode fuel decl rawp q out result)as names.
  assert(member:nth_error cvs m=Some(nth m cvs InductiveBlocks.defaultCV)).
  { apply nth_error_nth';rewrite <-names,length_map in hm;exact hm. }
  destruct(AcceptedHoleContext.member_facts C M H env env1 old first(fun _=>0)ops rawp p isRec cvs ctx holes ids
    block_run context_run growth(types(fun _=>0))index_fields m _ member)as[hfree[hbound[strip[sort'[len typed]]]]].
  assert(closed:looseBVarsBounded 0(cv_type(nth m cvs InductiveBlocks.defaultCV))=true).
  { apply SourceFrame.bounded_spec;lia. }
  destruct(InductiveBlocks.stripPis_rebuild _ _ _ _ strip)as[arity rebuild];rewrite <-rebuild in closed.
  destruct(BoundedTelescopeFrames.pis _ _ _ closed)as[hp hi];split;[exact hp|].
  rewrite Nat.add_0_l,len in hi;exact(proj1(BoundedTelescopeFrames.pis _ _ _ hi)).
Qed.
Lemma common:BoundedTelescopeFrames.Bounded 0(StoredLfpDatum.params datum(fun _=>0)).
Proof.
  apply former.
  pose proof(NestedStageReadings.names C M H env old mode fuel decl rawp q out result)as names.
  rewrite <-names,length_map;apply nth_error_Some.
  rewrite(NestedStoredParameters.first_member C M H env old mode fuel decl rawp q out result);discriminate.
Qed.
Lemma frames_scope:forall fs depth,NestedPosShape.FieldsFrame depth fs->ConstructorU4Slots.FieldsScoped depth fs.
Proof. induction fs;intros depth frames;[exact I|split;[apply SourceFramedReading.scope;exact(proj1 frames)|apply IHfs;exact(proj2 frames)]]. Qed.
Lemma constructor:forall m,m<length(ctxNames ctx)->forall d,In d(data m)->
  BoundedTelescopeFrames.Bounded(hiAt ctx 0)((fun d=>FlatTelescopeAccessibility.readFields(hiAt ctx 0)(NestedRootData.fields d)) d) /\
  forall e,In e((fun d=>map(readAt(hiAt ctx 0+NestedRootData.arity d))(getAppArgs(NestedRootData.result d))) d)->
    looseBVarsBounded(hiAt ctx 0+length((fun d=>FlatTelescopeAccessibility.readFields(hiAt ctx 0)(NestedRootData.fields d)) d))e=true.
Proof.
  intros m hm d hd.
  destruct(NestedStoredFieldReading.checked C M H env old mode fuel sourceNp decl rawp q out result shape m hm d hd)
    as[unique'[crest[ty[sv[trees[infer'[sort'[walk rest]]]]]]]].
  assert(framed:SourceFrame.Frame(hiAt ctx 0)(NestedRootData.crest d)).
  { eapply NestedStageReadings.raw_framed with(sourceNp:=sourceNp);eassumption. }
  pose proof(NestedPosShape.telescope ops env1 ctx
    (SourceNestedReading.normal_frame env1 first(fun _=>0)ops
      (SourceKnot.whnf_sound env1 first(fun _=>0)(CoreKnot.pureKnot mode fuel)
        (NestedConstructorConstruction.first_calls C M H env old mode fuel decl rawp q out result(fun _=>0)mode fuel verified)))
    _ _ walk)as shape'.
  cbn[NestedPosShape.TelescopeOutput]in shape';rewrite Nat.add_0_r in shape'.
  destruct(shape' framed)as[fields[resultframe[kinds count]]].
  split;[apply BoundedReadFields.fields;apply frames_scope;exact fields|].
  intros e inside;cbn beta;rewrite ConstructorFieldInvariants.readFields_length,count.
  exact(BoundedReadFields.results _ _(SourceFramedReading.scope _ _ resultframe)e inside).
Qed.
Theorem fields:forall m,m<length(ctxNames ctx)->forall fs,In fs(SourceNestedBlockAccessibility.fields ctx data m)->
  BoundedTelescopeFrames.Bounded(ctxNumParams ctx+length(ctxNames ctx))fs.
Proof.
  intros m hm fs hin;apply in_map_iff in hin as[d[<- hd]].
  replace(ctxNumParams ctx+length(ctxNames ctx))with(hiAt ctx 0)by(unfold hiAt;lia).
  exact(proj1(constructor m hm d hd)).
Qed.
Theorem results:forall m,m<length(ctxNames ctx)->forall j,j<length(SourceNestedBlockAccessibility.fields ctx data m)->forall e,
  In e(nth j(SourceNestedBlockAccessibility.results ctx data m)[])->
  looseBVarsBounded(ctxNumParams ctx+length(ctxNames ctx)+length(nth j(SourceNestedBlockAccessibility.fields ctx data m)[]))e=true.
Proof.
  intros m hm j hj e he;unfold SourceNestedBlockAccessibility.fields in hj;rewrite length_map in hj.
  set(d:=nth j(data m)NestedRootData.default).
  assert(hd:In d(data m))by(apply nth_In;exact hj).
  unfold SourceNestedBlockAccessibility.results in he;rewrite nth_indep with(d':=(fun d=>map(readAt(hiAt ctx 0+NestedRootData.arity d))(getAppArgs(NestedRootData.result d))) NestedRootData.default)in he
    by(rewrite length_map;exact hj);rewrite(map_nth(fun d=>map(readAt(hiAt ctx 0+NestedRootData.arity d))(getAppArgs(NestedRootData.result d)))(data m)NestedRootData.default j)in he.
  unfold SourceNestedBlockAccessibility.fields;rewrite nth_indep with(d':=(fun d=>FlatTelescopeAccessibility.readFields(hiAt ctx 0)(NestedRootData.fields d)) NestedRootData.default)
    by(rewrite length_map;exact hj);rewrite(map_nth(fun d=>FlatTelescopeAccessibility.readFields(hiAt ctx 0)(NestedRootData.fields d))(data m)NestedRootData.default j).
  replace(ctxNumParams ctx+length(ctxNames ctx))with(hiAt ctx 0)by(unfold hiAt;lia).
  exact(proj2(constructor m hm d hd)e he).
Qed.
End Indices.
End NestedStoredScopes.
Print Assumptions NestedStoredScopes.results.
