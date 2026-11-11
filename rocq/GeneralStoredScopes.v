(** The executed former and constructor checks bound all stored expressions
    by their parameter, member-hole and preceding-field contexts. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Tuple Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockTail CoreKnot SourceClaims
  FormerCheckFacts AcceptedMotiveRange AcceptedIndexBounds AcceptedParameterIndexBounds AcceptedHoleContext
  GeneralBlockConstruction GeneralBlockReadings GeneralStoredParameters GeneralStoredDatum
  SourceFlatPassWitness SourceInstalledInvariant SourceInstalledResolution SourceServices
  SourceRawTelescope StoredFieldsTyping StoredLfpDatum TupleTower HoleMono HoleFrame FlatTeleAcc
  SourceFramedReading SourceConstructorAnnotations SourceConstructorSizing ConstructorStageConditions
  RecordedConstructorChecks AbsoluteFieldChecks SourceFlatBlockAccessibility FlatBlockAccess
  GeneralStoredFieldReading StoredIndexedFrame SourceNormalFieldTyping IndexedCtor StoredIndexedDatum
  GeneralStoredFields SourceCandidateIndexFit AcceptedCtorReturn ConstructorGroupFacts ConstructorBatchFacts
  BoundedTelescopeFrames BoundedReadFields SourceFieldInvariants FieldInvariants FieldWalkFacts SourceFrame.
Import ListNotations.
Unset Implicit Arguments.
Module GeneralStoredScopes.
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
Lemma former:forall m,m<length(ctxNames ctx)->
  BoundedTelescopeFrames.Bounded 0(AcceptedMotiveRange.parameters cvs ctx m) /\
  BoundedTelescopeFrames.Bounded(ctxNumParams ctx)(ids m).
Proof.
  intros m hm.
  pose proof(GeneralBlockReadings.names C M H env old mode fuel rawp q out result)as names.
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
Lemma common:BoundedTelescopeFrames.Bounded 0(D.params datum(fun _=>0)).
Proof.
  apply former.
  pose proof(GeneralBlockReadings.names C M H env old mode fuel rawp q out result)as names.
  rewrite <-names,length_map;apply nth_error_Some.
  rewrite(GeneralStoredParameters.first_member C M H env old mode fuel rawp q out result);discriminate.
Qed.
Lemma constructor:forall m,m<length(ctxNames ctx)->forall d,In d(data m)->
  BoundedTelescopeFrames.Bounded(hiAt ctx 0)(FlatBlockAccessibility.normalFields ctx d) /\
  forall e,In e(FlatBlockAccessibility.resultIndices ctx d)->
    looseBVarsBounded(hiAt ctx 0+length(FlatBlockAccessibility.normalFields ctx d))e=true.
Proof.
  intros m hm d hd.
  destruct(GeneralBlockReadings.checked C M H env old mode fuel rawp q out result m hm d hd)as[walk guards].
  assert(framed:SourceFrame.Frame(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d)).
  { eapply GeneralBlockReadings.raw_framed with(sourceNp:=sourceNp)(decl:=decl);eassumption. }
  assert(normal_frame:forall dep e nf,SourceFrame.Frame dep e->opWhnf ops env1 dep e=ret nf->SourceFrame.Frame dep nf).
  { intros dep e nf frame run;exact(proj1(normal(fun _=>0)dep e nf run frame)). }
  destruct(SourceFieldInvariants.fields_scoped ops env1 normal_frame ctx[]_ _ _ _ _ _ _ walk framed)as[ha[hn hr]].
  split;[apply BoundedReadFields.fields;exact hn|].
  intros e he;unfold FlatBlockAccessibility.normalFields;rewrite ConstructorFieldInvariants.readFields_length.
  destruct(ConstructorFieldWalk.fieldsD_lengths _ _ _ _ _ _ _ _ _ _ _ walk)as[_[_ hlen]];rewrite hlen.
  exact(BoundedReadFields.results _ _ hr e he).
Qed.
Theorem fields:forall m,m<length(ctxNames ctx)->forall fs,In fs(FlatBlockAccessibility.fields ctx data m)->
  BoundedTelescopeFrames.Bounded(ctxNumParams ctx+length(ctxNames ctx))fs.
Proof.
  intros m hm fs hin;apply in_map_iff in hin as[d[<- hd]].
  replace(ctxNumParams ctx+length(ctxNames ctx))with(hiAt ctx 0)by(unfold hiAt;lia).
  exact(proj1(constructor m hm d hd)).
Qed.
Theorem results:forall m,m<length(ctxNames ctx)->forall j,j<length(FlatBlockAccessibility.fields ctx data m)->forall e,
  In e(nth j(FlatBlockAccessibility.results ctx data m)[])->
  looseBVarsBounded(ctxNumParams ctx+length(ctxNames ctx)+length(nth j(FlatBlockAccessibility.fields ctx data m)[]))e=true.
Proof.
  intros m hm j hj e he;unfold FlatBlockAccessibility.fields in hj;rewrite length_map in hj.
  set(d:=nth j(data m)FlatBlockAccessibility.defaultDatum).
  assert(hd:In d(data m))by(apply nth_In;exact hj).
  unfold FlatBlockAccessibility.results in he;rewrite nth_indep with(d':=FlatBlockAccessibility.resultIndices ctx FlatBlockAccessibility.defaultDatum)in he
    by(rewrite length_map;exact hj);rewrite map_nth in he.
  unfold FlatBlockAccessibility.fields;rewrite nth_indep with(d':=FlatBlockAccessibility.normalFields ctx FlatBlockAccessibility.defaultDatum)
    by(rewrite length_map;exact hj);rewrite map_nth.
  replace(ctxNumParams ctx+length(ctxNames ctx))with(hiAt ctx 0)by(unfold hiAt;lia).
  exact(proj2(constructor m hm d hd)e he).
Qed.
End Indices.
End GeneralStoredScopes.
Print Assumptions GeneralStoredScopes.results.
