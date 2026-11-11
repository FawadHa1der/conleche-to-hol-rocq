(** The canonical selected outside class is realized at its actual
    recursor-prefix frame. Executed parameter inference supplies the fit;
    old-key reading and closed stored parameter domains justify removing
    the motive/minor prefix and choosing the source's lower frame. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics LevelCompare
  BlockParts BlockInstall BlockPositivity BlockRecursor OpenTyping SourceFrame SourceClaims SourceIotaCertificates
  CoreReduction CoreKnot HoleMono StoredLfpDatum StoredContainerCoverage StoredPresentationVisibility
  SourceSignedContext StoredClassTarget StoredFamilySelection StoredGroupCoordinates
  ClassOutsideFacts ClassPinRuns SourceSelectedClassParameters StoredParameterBase SourceTargetClasses SourceTargetKeyFrame.
Unset Implicit Arguments.
Module SourceSelectedClassFrame.
Import BlockInstallation BlockPositivity BlockRecursors OpenTyping CoreReduction CoreKnot.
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
Theorem realized:forall p out c values base fuel gamma,
  let major:=SourceTargetClasses.major out c in
  let parameters:=HoleMonotonicity.consList(firstn(InductiveBlocks.bs_nP p)values)base in
  ctxNames ctx=InductiveBlocks.memberNames p->ClassOutsideFacts.Holds env p major->majorMember major=None->
  ClassPinRuns.Holds(opsAt mode fuel)env(InductiveBlocks.bs_nP p)major->
  length values=InductiveBlocks.rulePrefixAt p c->InductiveBlocks.bs_nP p<=length values->
  length gamma=InductiveBlocks.bs_nP p->Sat cval env phi gamma parameters->
  Forall(SourceIotaCertificates.Good env model phi(InductiveBlocks.bs_nP p)gamma parameters)(majorArgs major)->
  exists datum cv caps,
    StoredFamilySelection.select env blocks(majorInd major)=Some datum /\
    StoredClassTarget.Matches C M H env blocks datum(StoredGroupCoordinates.index datum(majorInd major))major /\
    Env_find env(majorInd major)=Some(CIInd cv caps) /\length(majorLevels major)=length(cv_lparams cv) /\
    let psi:=UniverseCompare.substFn phi(cv_lparams cv)(majorLevels major)in
    StoredLfpDatum.ParameterSat C M H datum psi(SourceTargetClasses.frame C M H cval env p out phi base values c) /\
    StoredLfpDatum.level datum psi=Level_eval phi(InductiveBlocks.bs_resSort p).
Proof.
  intros p out c values base fuel gamma major parameters names facts none pins prefix_width param_bound depth sat arguments.
  destruct(SourceSelectedClassParameters.target C M H env model ctx phi mode foundation
    infer_calls defeq_calls eager_calls p major fuel gamma parameters names facts none pins depth sat arguments)
    as[datum[cv[caps[chosen[selected[found[arity[satisfied universe]]]]]]]].
  exists datum,cv,caps;split;[exact chosen|split;[exact selected|split;[exact found|split;[exact arity|split;[|exact universe]]]]].
  assert(frames:Forall(SourceFrame.Frame(InductiveBlocks.bs_nP p))(majorArgs major)).
  { eapply Forall_impl;[|exact arguments];intros a good;exact(proj1 good). }
  rewrite(SourceTargetKeyFrame.outside C M H cval env phi base TupleExt p out c values prefix_width param_bound none frames).
  pose proof(StoredClassTarget.recorded C M H env blocks datum _ major selected)as recorded.
  apply(StoredParameterBase.rebase C M H env cval datum
    (StoredContainerCoverage.clauses C M H cval presentations datum recorded)
    (SourceSignedContext.signatures C M H env cval ctx foundation datum recorded)
    (SourceSignedContext.syntax C M H env cval ctx foundation datum recorded)
    (StoredGroupCoordinates.index datum(majorInd major))_ _ parameters base
    (StoredClassTarget.bound C M H env blocks datum _ major selected)).
  - rewrite length_map,(StoredClassTarget.parameters C M H env blocks datum _ major selected).
    destruct(proj1 facts none)as[_[_[count _]]];exact count.
  - exact satisfied.
Qed.
End Frame.
End SourceSelectedClassFrame.
Print Assumptions SourceSelectedClassFrame.realized.
