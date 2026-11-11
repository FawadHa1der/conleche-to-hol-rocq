(** Full nested retained fields are typed and universe-bounded at every
    candidate tuple over the actual common parameter context. PosD and the
    executed absolute-sort checks supply these laws, including all nested
    container branches. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Tuple TupleTower Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockTail CoreKnot SourceClaims SourceKnot SourceServices
  FormerCheckFacts AcceptedMotiveRange AcceptedIndexBounds NestedConstructorConstruction NestedStageReadings
  NestedStoredParameters NestedStoredDatum NestedPassFacts SourceInstalledInvariant
  StoredLfpDatum HoleMono HoleFrame FlatTeleAcc SourceFramedReading ParameterContextBridge NestedMonoMotive
  SourceVariableBindings SourceNestedTelescope SourceNestedBlockAccessibility NestedAcceptedContexts
  NestedRootData NestedConstructorChecks NestedAbsoluteData SourceSignedNestedBlock.
Import ListNotations.
Unset Implicit Arguments.
Module NestedStoredFieldReading.
Import BlockInstallation BlockPositivity UniformBlockInstall.
Section Readings.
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
Local Abbreviation dss:=(NestedConstructorConstruction.data C M H env old mode fuel decl rawp q out result).
Local Abbreviation data:=(fun m=>nth m dss[]).
Local Abbreviation w psi:=(Level_eval psi(ctxSort ctx)).
Local Abbreviation u psi:=(fun m=>Level_eval psi(AcceptedIndexBounds.level ctx rows m)).
Local Abbreviation datum:=(NestedStoredDatum.datum C M H env old mode fuel decl rawp q out result).
Local Definition facts:=NestedConstructorConstruction.source C M H env old mode fuel decl rawp q out result.
Local Definition block_run:=NestedPassFacts.formers _ _ _ _ _ _ _ facts.
Local Definition context_run:=NestedPassFacts.context _ _ _ _ _ _ _ facts.
Local Definition alignment:=NestedPassFacts.alignment _ _ _ _ _ _ _ facts.
Local Definition groups_run:=NestedPassFacts.groups _ _ _ _ _ _ _ facts.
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
Definition current phi f:=NestedConstructorConstruction.first_calls C M H env old mode fuel decl rawp q out result phi mode f verified.
Definition infer:=SourceServices.infer env1 first(CoreKnot.pureKnot mode fuel)(fun psi=>current psi fuel).
Definition sort:=SourceServices.sort env1 first(CoreKnot.pureKnot mode fuel)(fun psi=>current psi fuel).
Definition normal phi:=SourceKnot.whnf_sound env1 first phi(CoreKnot.pureKnot mode fuel)(current phi fuel).
Lemma checked:forall m,m<length(ctxNames ctx)->forall d,In d(data m)->NestedRootData.Checked ops env1 ctx holes d.
Proof.
  intros m hm d inside;exact(proj2(proj2(NestedConstructorChecks.datum ops env env1 sourceNp decl rawp p isRec cvs ctx holes ids
    (passCtors q)(passSorts q)dss shape block_run context_run index_fields groups_run alignment m d inside))).
Qed.
Lemma absolute:forall m,m<length(ctxNames ctx)->forall d,In d(data m)->NestedAbsoluteData.Checked ops env1 ctx d.
Proof.
  pose proof(NestedAbsoluteData.groups ops env1 ctx holes(passCtors q)dss alignment abs_run)as all.
  intros m bound d inside;change(In d(nth m dss[]))in inside;destruct(nth_error dss m)as[row|]eqn:atrow.
  - rewrite(nth_error_nth _ _ [] atrow)in inside.
    exact(proj1(Forall_forall _ _)(proj1(Forall_forall _ _)all row(nth_error_In _ _ atrow))d inside).
  - apply nth_error_None in atrow;rewrite nth_overflow in inside by exact atrow;contradiction.
Qed.
Lemma annotation:forall psi m d,In d(data m)->ParameterContextBridge.FramedType cval env1 psi
  (SourceVariableBindings.ContextOf(ctxParams ctx++holes))(hiAt ctx 0)(NestedRootData.crest d).
Proof.
  intros psi;eapply NestedAcceptedContexts.framed with(env0:=env)(np:=sourceNp)(decl:=decl)(rawp:=rawp)(p:=p)
    (isRec:=isRec)(cvs:=cvs)(ids:=ids)(ctors:=passCtors q)(sorts:=passSorts q).
  all:first[eassumption|exact block_run|exact context_run|exact unique|exact index_fields|exact alignment|exact groups_run|
    exact(infer psi)|exact(sort psi)].
Qed.
Theorem satisfied:forall psi rho,StoredLfpDatum.ParameterSat C M H datum psi rho->
  NestedMonoMotive.Satisfied env1 first psi(ctxParams ctx++holes)
    (MemberHoleFrames.accRel C M H cval env1 psi(w psi)(length(ctxNames ctx))(u psi)ids rho).
Proof.
  intros psi rho sat.
  destruct(NestedStoredParameters.reconstruct C M H env old mode fuel decl rawp q out result installed verified psi rho sat)
    as[values[base[len[agree fits]]]].
  pose proof(TupleExt _ _ agree)as equal;rewrite <-equal.
  eapply NestedAcceptedContexts.satisfied with(env0:=env)(model0:=old)(ops:=ops)(rawp:=rawp)(p:=p)
    (isRec:=isRec)(cvs:=cvs)(base:=base);try eassumption.
  all:first[exact block_run|exact context_run|exact unique|exact index_fields|exact growth|exact(types psi)].
Qed.
Theorem annotated:forall psi rho,StoredLfpDatum.ParameterSat C M H datum psi rho->forall m d,In d(data m)->
  SourceFramedReading.On env1 first psi(MemberHoleFrames.accRel C M H cval env1 psi(w psi)(length(ctxNames ctx))(u psi)ids rho)
    (hiAt ctx 0)(NestedRootData.crest d).
Proof.
  intros psi rho sat m d inside;split.
  - exact(proj1(annotation psi m d inside)).
  - intros r s related;split;exists(SourceVariableBindings.ContextOf(ctxParams ctx++holes));split;
      first[exact(annotation psi m d inside)|exact(proj1(satisfied psi rho sat r s related))|exact(proj2(satisfied psi rho sat r s related))].
Qed.
Theorem reading:forall psi rho,StoredLfpDatum.ParameterSat C M H datum psi rho->forall X,
  Tuples.InTupleSpace C M(w psi)(length(ctxNames ctx))(MemberHoleFrames.indices C M H cval env1 psi(u psi)ids rho)X->
  forall m d,In d(data m)->SourceFramedReading.At env1 first psi
    (MemberHoleFrames.frame C M H cval env1 psi(length(ctxNames ctx))(u psi)ids rho X)(hiAt ctx 0)(NestedRootData.crest d).
Proof.
  intros psi rho sat X candidate m d inside.
  exact(proj1(proj2(annotated psi rho sat m d inside)_ _
    (MemberHoleFrames.accRel_refl C M H cval env1 psi(w psi)_ _ _ rho X candidate))).
Qed.
Theorem sized:forall psi rho,StoredLfpDatum.ParameterSat C M H datum psi rho->forall m,m<length(ctxNames ctx)->forall d,In d(data m)->
  FlatTelescopeAccessibility.FieldsBoundOn C M H cval env1 psi(w psi)
    (MemberHoleFrames.accRel C M H cval env1 psi(w psi)(length(ctxNames ctx))(u psi)ids rho)
    (FlatTelescopeAccessibility.readFields(hiAt ctx 0)(NestedRootData.fields d)).
Proof.
  intros psi rho sat;eapply SourceSignedNestedBlock.domains with(holes:=holes)(vars:=ctxParams ctx++holes).
  all:first[exact(satisfied psi rho sat)|exact checked|intros m bound d inside;exact(annotation psi m d inside)|exact absolute|exact(current psi)].
Qed.
Theorem fields_bound:forall psi rho,StoredLfpDatum.ParameterSat C M H datum psi rho->forall X,
  Tuples.InTupleSpace C M(w psi)(length(ctxNames ctx))(MemberHoleFrames.indices C M H cval env1 psi(u psi)ids rho)X->
  forall m,m<length(ctxNames ctx)->forall fs,In fs(SourceNestedBlockAccessibility.fields ctx data m)->w psi<>0->
  TupleTowers.BoundS C M(w psi)(TupleTowers.teleOfFields C M H cval env1 psi
    (MemberHoleFrames.frame C M H cval env1 psi(length(ctxNames ctx))(u psi)ids rho X)fs).
Proof.
  intros psi rho sat X candidate m member fs inside positive.
  apply in_map_iff in inside as[d[<- inside]].
  exact(sized psi rho sat m member d inside _ _
    (MemberHoleFrames.accRel_refl C M H cval env1 psi(w psi)_ _ _ rho X candidate)positive).
Qed.
End Readings.
End NestedStoredFieldReading.
Print Assumptions NestedStoredFieldReading.fields_bound.
