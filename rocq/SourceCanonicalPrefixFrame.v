(** The concrete lookup-selected class family satisfies its stored laws
    at every fitted source prefix. Existential selection witnesses are
    eliminated in favor of the class family's computed projections. *)
From Stdlib Require Import Lists.List micromega.Lia.
Import ListNotations.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics LevelCompare
  BlockParts BlockInstall BlockPositivity BlockRecursor OpenTyping SourceFrame SourceClaims SourceIotaCertificates
  CoreReduction CoreKnot HoleMono StoredLfpDatum StoredContainerCoverage StoredPresentationVisibility
  SourceSignedContext StoredClassTarget StoredFamilySelection StoredGroupCoordinates
  ClassOutsideFacts ClassPinRuns SourceSelectedClassParameters StoredParameterBase SourceTargetClasses SourceTargetKeyFrame
  SourceSelectedClassFrame ClassGeneratedInputs SourceVariableBindings SourceBindingContext SourceOpenBindings BlockRecCheck SourceGeneratedClassFrame SourceReturnedPrefix
  GeneratedParameterSatisfaction SourceRecursorWitness GeneratedPrefixClosed SourceLevelSupport SourceConstants
  OpenSyntaxFacts CtorReturn FieldInvariants FlatTeleAcc SourcePrefixClassFrame SourceCanonicalClasses.
Unset Implicit Arguments.
Module SourceCanonicalPrefixFrame.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck OpenTyping OpenSyntaxFacts CoreReduction CoreKnot.
Section Frame.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(ctx:NestCtx)(phi:Name->nat)(mode:CheckMode).
Local Abbreviation cval:=(em_cval model).
Variable own:StoredLfpDatum.Data V.
Variable foundation:SourceSignedContext.Holds C M H env cval ctx.
Let presentations:=StoredPresentationVisibility.presentations C M H env cval
  (SourceSignedContext.recorded C M H env cval ctx foundation).
Let blocks:=StoredContainerCoverage.blocks C M H cval presentations.
Hypothesis infer_calls:forall fuel d e T,infer(pureKnot mode fuel)env d e=ret T->SourceClaims.Full env model phi d e T.
Hypothesis defeq_calls:forall fuel d a b,defeq(pureKnot mode fuel)env d a b=ret true->SourceClaims.DefEq env model phi d a b.
Hypothesis eager_calls:forall fuel d a b,defeqE(pureKnot mode fuel)env d a b=ret true->SourceClaims.DefEq env model phi d a b.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g).
Definition Holds p out base values position:=
  let datum:=SourceCanonicalClasses.datum own blocks env out position in
  let member:=SourceCanonicalClasses.member own blocks env p out position in
  let psi:=SourceCanonicalClasses.levels env out phi position in
  StoredLfpDatum.Clause C M H datum cval /\member<StoredLfpDatum.members datum /\
  StoredLfpDatum.ParameterSat C M H datum psi(SourceTargetClasses.frame C M H cval env p out phi base values position) /\
  StoredLfpDatum.level datum psi=Level_eval phi(InductiveBlocks.bs_resSort p).
Theorem realized:forall env2 p params ctors rd initial nested table cvs block out g pre gens
  position rowcv rowmajor rhss first caps tail values base fuel,
  let major:=SourceTargetClasses.major out position in
  ctxNames ctx=InductiveBlocks.memberNames p->
  Env_find env(cv_name first)=Some(CIInd first caps)->
  SourceConstants.ClosedWithParams(cv_lparams first)(cv_type first)->
  openPisAtFvars(InductiveBlocks.bs_nP p)(cv_type first)0=Some(params,tail)->
  checkBlockClasses(opsAt mode fuel)env p params ctors=ret(rd,initial)->
  genRecCheck(opsAt mode fuel)env2 p nested params table rd initial cvs block=ret out->
  SourceRecursorWitness.Facts(opsAt mode fuel)env2 p nested params table rd initial cvs block out g pre gens->
  GeneratedPrefixClosed.SourceClosed g->
  (forall c,GeneratedPrefixClosed.Closed(nth c(genFormerTys g)defaultExpr))->
  nth_error out position=Some(rowcv,(rowmajor,rhss))->majorMember major=None->
  HoleMonotonicity.SpineFit cval env phi base(SourceTargetClasses.prefixDomains p out position)values->
  Holds p out base values position.
Proof.
  intros env2 p params ctors rd initial nested table cvs block out g pre gens position rowcv rowmajor rhss
    first caps tail values base fuel major names found scoped opened checked_run generated_run facts closed formers row none fitted.
  destruct(SourcePrefixClassFrame.realized C M H env model ctx phi mode foundation infer_calls defeq_calls eager_calls
    TupleExt env2 p params ctors rd initial nested table cvs block out g pre gens position rowcv rowmajor rhss
    first caps tail values base fuel names found scoped opened checked_run generated_run facts closed formers row none fitted)
    as[datum[cv[caps'[chosen[selected[lookup[arity[satisfied universe]]]]]]]].
  destruct(SourceCanonicalClasses.selected own blocks env p out phi position datum cv caps' none chosen lookup)
    as[data_equal[member_equal levels_equal]].
  unfold Holds;rewrite data_equal,member_equal,levels_equal.
  split.
  - exact(StoredContainerCoverage.clauses C M H cval presentations datum
      (StoredClassTarget.recorded C M H env blocks datum _ major selected)).
  - split;[exact(StoredClassTarget.bound C M H env blocks datum _ major selected)|exact(conj satisfied universe)].
Qed.
End Frame.
End SourceCanonicalPrefixFrame.
Print Assumptions SourceCanonicalPrefixFrame.realized.
