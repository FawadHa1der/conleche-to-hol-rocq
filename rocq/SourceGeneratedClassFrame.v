(** Exact source variable bindings discharge the key-context premises
    for classes returned by the executed generated-recursor checker. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics LevelCompare
  BlockParts BlockInstall BlockPositivity BlockRecursor OpenTyping SourceFrame SourceClaims SourceIotaCertificates
  CoreReduction CoreKnot HoleMono StoredLfpDatum StoredContainerCoverage StoredPresentationVisibility
  SourceSignedContext StoredClassTarget StoredFamilySelection StoredGroupCoordinates
  ClassOutsideFacts ClassPinRuns SourceSelectedClassParameters StoredParameterBase SourceTargetClasses SourceTargetKeyFrame
  SourceSelectedClassFrame ClassGeneratedInputs SourceVariableBindings SourceBindingContext SourceOpenBindings BlockRecCheck.
Unset Implicit Arguments.
Module SourceGeneratedClassFrame.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck OpenTyping CoreReduction CoreKnot.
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
Theorem realized:forall env2 p params ctors rd initial nested table cvs block out c values base fuel,
  let major:=SourceTargetClasses.major out c in
  let parameters:=HoleMonotonicity.consList(firstn(InductiveBlocks.bs_nP p)values)base in
  ctxNames ctx=InductiveBlocks.memberNames p->
  SourceOpenBindings.Bound params->length params=InductiveBlocks.bs_nP p->
  checkBlockClasses(opsAt mode fuel)env p params ctors=ret(rd,initial)->
  genRecCheck(opsAt mode fuel)env2 p nested params table rd initial cvs block=ret out->
  c<length out->majorMember major=None->
  length values=InductiveBlocks.rulePrefixAt p c->InductiveBlocks.bs_nP p<=length values->
  Sat cval env phi(SourceVariableBindings.ContextOf params)parameters->
  exists datum cv caps,
    StoredFamilySelection.select env blocks(majorInd major)=Some datum /\
    StoredClassTarget.Matches C M H env blocks datum(StoredGroupCoordinates.index datum(majorInd major))major /\
    Env_find env(majorInd major)=Some(CIInd cv caps) /\length(majorLevels major)=length(cv_lparams cv) /\
    let psi:=UniverseCompare.substFn phi(cv_lparams cv)(majorLevels major)in
    StoredLfpDatum.ParameterSat C M H datum psi(SourceTargetClasses.frame C M H cval env p out phi base values c) /\
    StoredLfpDatum.level datum psi=Level_eval phi(InductiveBlocks.bs_resSort p).
Proof.
  intros env2 p params ctors rd initial nested table cvs block out c values base fuel major parameters
    names bounded count checked_run generated_run selected none prefix_width param_bound sat.
  pose proof(ClassGeneratedInputs.generated _ _ _ _ _ _ _ _ _ _ _ _ _ bounded count checked_run generated_run)as all_inputs.
  assert(inputs:ClassGeneratedInputs.Holds(opsAt mode fuel)env p params major).
  { unfold major,SourceTargetClasses.major;apply(proj1(Forall_forall _ _)all_inputs);apply nth_In;exact selected. }
  destruct inputs as[facts[pins[frames known]]].
  apply(SourceSelectedClassFrame.realized C M H env model ctx phi mode foundation infer_calls defeq_calls eager_calls
    TupleExt p out c values base fuel(SourceVariableBindings.ContextOf params));try assumption.
  - rewrite SourceVariableBindings.context_length;exact count.
  - apply Forall_forall;intros e belongs.
    pose proof(proj1(Forall_forall _ _)frames e belongs)as framed.
    pose proof(SourceVariableBindings.exact_bindings params e(proj1(Forall_forall _ _)known e belongs))as exact_binding.
    rewrite count in exact_binding.
    destruct(SourceBindingContext.context cval env phi(InductiveBlocks.bs_nP p)
      (SourceVariableBindings.ContextOf params)e ltac:(rewrite SourceVariableBindings.context_length;exact count)
      framed exact_binding)as[context leaves].
    split;[exact framed|split;[exact context|exact(leaves parameters sat)]].
Qed.
End Frame.
End SourceGeneratedClassFrame.
Print Assumptions SourceGeneratedClassFrame.realized.
