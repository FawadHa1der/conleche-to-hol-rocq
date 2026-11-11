(** Fitted actual returned prefixes supply the parameter-context premises
    of the outside class model. The retained first former gives its real
    parameter opening and type; no context-satisfaction premise remains. *)
From Stdlib Require Import Lists.List micromega.Lia.
Import ListNotations.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics LevelCompare
  BlockParts BlockInstall BlockPositivity BlockRecursor OpenTyping SourceFrame SourceClaims SourceIotaCertificates
  CoreReduction CoreKnot HoleMono StoredLfpDatum StoredContainerCoverage StoredPresentationVisibility
  SourceSignedContext StoredClassTarget StoredFamilySelection StoredGroupCoordinates
  ClassOutsideFacts ClassPinRuns SourceSelectedClassParameters StoredParameterBase SourceTargetClasses SourceTargetKeyFrame
  SourceSelectedClassFrame ClassGeneratedInputs SourceVariableBindings SourceBindingContext SourceOpenBindings BlockRecCheck SourceGeneratedClassFrame SourceReturnedPrefix
  GeneratedParameterSatisfaction SourceRecursorWitness GeneratedPrefixClosed SourceLevelSupport SourceConstants
  OpenSyntaxFacts CtorReturn FieldInvariants FlatTeleAcc.
Unset Implicit Arguments.
Module SourcePrefixClassFrame.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck OpenTyping OpenSyntaxFacts CoreReduction CoreKnot.
Section Frame.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(ctx:NestCtx)(phi:Name->nat)(mode:CheckMode).
Local Abbreviation cval:=(em_cval model).
Variable foundation:SourceSignedContext.Holds C M H env cval ctx.
Let presentations:=StoredPresentationVisibility.presentations C M H env cval
  (SourceSignedContext.recorded C M H env cval ctx foundation).
Let blocks:=StoredContainerCoverage.blocks C M H cval presentations.
Hypothesis infer_calls:forall fuel d e T,infer(pureKnot mode fuel)env d e=ret T->SourceClaims.Full env model phi d e T.
Hypothesis defeq_calls:forall fuel d a b,defeq(pureKnot mode fuel)env d a b=ret true->SourceClaims.DefEq env model phi d a b.
Hypothesis eager_calls:forall fuel d a b,defeqE(pureKnot mode fuel)env d a b=ret true->SourceClaims.DefEq env model phi d a b.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g).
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
  exists datum cv caps,
    StoredFamilySelection.select env blocks(majorInd major)=Some datum /\
    StoredClassTarget.Matches C M H env blocks datum(StoredGroupCoordinates.index datum(majorInd major))major /\
    Env_find env(majorInd major)=Some(CIInd cv caps) /\length(majorLevels major)=length(cv_lparams cv) /\
    let psi:=UniverseCompare.substFn phi(cv_lparams cv)(majorLevels major)in
    StoredLfpDatum.ParameterSat C M H datum psi(SourceTargetClasses.frame C M H cval env p out phi base values position) /\
    StoredLfpDatum.level datum psi=Level_eval phi(InductiveBlocks.bs_resSort p).
Proof.
  intros env2 p params ctors rd initial nested table cvs block out g pre gens position rowcv rowmajor rhss
    first caps tail values base fuel major names found scoped opened checked_run generated_run facts closed formers row none fitted.
  destruct scoped as[declared[no_free no_bound]].
  pose proof(proj1(openPisAtFvars_vars _ _ _ _ _ opened))as count.
  pose proof(proj1(SourceOpenBindings.closed _ _ _ _ no_free no_bound opened))as bounded.
  destruct(SourceReturnedPrefix.at_row _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts count closed formers _ _ _ _ row)
    as[prefix_width prefix_domains].
  rewrite prefix_domains in fitted.
  assert(gen_open:openPisAtFvars(genNumParams g)(cv_type first)0=Some(genParams g,tail)).
  { rewrite(SourceRecursorWitness.parameters _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts),
      (SourceRecursorWitness.parameter_count _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts);exact opened. }
  destruct(GeneratedParameterSatisfaction.satisfied C M H cval env phi g pre(cv_type first)tail
    (SourceRecursorWitness.prefix_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)no_free no_bound
    (SourceLevelSupport.raw_type env model(cv_name first)(CIInd first caps)found(conj declared(conj no_free no_bound))phi)
    gen_open values base fitted)as[param_bound satisfied].
  rewrite(SourceRecursorWitness.parameters _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts),
    (SourceRecursorWitness.parameter_count _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)in satisfied.
  rewrite(SourceRecursorWitness.parameter_count _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)in param_bound.
  apply(SourceGeneratedClassFrame.realized C M H env model ctx phi mode foundation infer_calls defeq_calls eager_calls
    TupleExt env2 p params ctors rd initial nested table cvs block out position values base fuel);
    try assumption.
  - apply nth_error_Some;rewrite row;discriminate.
  - rewrite prefix_width;rewrite(ConstructorReturnReading.spineFit_length V ST cval env phi _ _ _ fitted),
      ConstructorFieldInvariants.readFields_length;reflexivity.
Qed.
End Frame.
End SourcePrefixClassFrame.
Print Assumptions SourcePrefixClassFrame.realized.
