(** Actual outside-class pin inference establishes the canonical recorded
    class's parameter frame at the source-preserving level valuation.
    Selection, constructor metadata, universe equality and parameter
    satisfaction refer to the same stored datum. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics LevelCompare
  BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck OpenTyping SourceClaims
  SourceIotaCertificates CoreReduction CoreKnot HoleMono StoredLfpDatum StoredFormerSyntax
  StoredContainerCoverage StoredPresentationVisibility SourceSignedContext StoredClassTarget StoredClassArity
  StoredFamilySelection StoredGroupCoordinates StoredClassSelection ClassOutsideFacts ClassSeedInputs ClassPinRuns
  SourceStoredParameters.
Unset Implicit Arguments.
Module SourceSelectedClassParameters.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck OpenTyping CoreReduction CoreKnot.
Section Parameters.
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
Definition Realized p major rho:=exists datum cv caps,
  StoredFamilySelection.select env blocks(majorInd major)=Some datum /\
  StoredClassTarget.Matches C M H env blocks datum(StoredGroupCoordinates.index datum(majorInd major))major /\
  Env_find env(majorInd major)=Some(CIInd cv caps) /\length(majorLevels major)=length(cv_lparams cv) /\
  let psi:=UniverseCompare.substFn phi(cv_lparams cv)(majorLevels major)in
  StoredLfpDatum.ParameterSat C M H datum psi
    (HoleMonotonicity.consList(map(fun a=>interp cval env phi rho(readAt(InductiveBlocks.bs_nP p)a))(majorArgs major))rho) /\
  StoredLfpDatum.level datum psi=Level_eval phi(InductiveBlocks.bs_resSort p).
Theorem target:forall p major fuel gamma rho,
  ctxNames ctx=InductiveBlocks.memberNames p->ClassOutsideFacts.Holds env p major->majorMember major=None->
  ClassPinRuns.Holds(opsAt mode fuel)env(InductiveBlocks.bs_nP p)major->
  length gamma=InductiveBlocks.bs_nP p->Sat cval env phi gamma rho->
  Forall(SourceIotaCertificates.Good env model phi(InductiveBlocks.bs_nP p)gamma rho)(majorArgs major)->
  Realized p major rho.
Proof.
  intros p major fuel gamma rho names facts none pins depth sat arguments.
  destruct(StoredClassSelection.selected C M H env ctx blocks
    (SourceSignedContext.coverage C M H env cval ctx foundation)
    (SourceSignedContext.readings C M H env cval ctx foundation)p major names(proj1 facts)none)
    as[datum[chosen selected]].
  set(member:=StoredGroupCoordinates.index datum(majorInd major))in *.
  pose proof(StoredClassTarget.recorded C M H env blocks datum member major selected)as recorded.
  pose proof(StoredClassTarget.bound C M H env blocks datum member major selected)as bound.
  pose proof(StoredClassTarget.name C M H env blocks datum member major selected)as name.
  pose proof(StoredClassTarget.parameters C M H env blocks datum member major selected)as count.
  pose proof(StoredContainerCoverage.clauses C M H cval presentations datum recorded)as clause.
  pose proof(SourceSignedContext.syntax C M H env cval ctx foundation datum recorded)as syntax.
  pose proof(SourceSignedContext.signatures C M H env cval ctx foundation datum recorded)as signature.
  destruct(StoredFormerSyntax.telescope env cval datum syntax member bound)as[cv[caps[found raw]]].
  destruct(proj1 facts none)as[external[nonquot[args container]]].
  destruct(pins none)as[argument_runs[out inferred]].
  assert(parameter_count:forall psi,length(majorArgs major)=length(StoredLfpDatum.params datum psi)).
  { intro psi;rewrite count;exact args. }
  destruct(SourceStoredParameters.preserving C M H env model phi mode(InductiveBlocks.bs_nP p)gamma rho
    (fun f=>infer_calls f(InductiveBlocks.bs_nP p))
    (fun f=>defeq_calls f(InductiveBlocks.bs_nP p))
    (fun f=>eager_calls f(InductiveBlocks.bs_nP p))datum clause signature syntax member cv caps
    (majorLevels major)(majorArgs major)fuel out bound found parameter_count depth sat arguments
    ltac:(rewrite name;exact inferred))as[arity satisfied].
  exists datum,cv,caps;split;[exact chosen|split;[exact selected|split;[rewrite <-name;exact found|split;[exact arity|split;[exact satisfied|]]]]].
  destruct(proj2 facts none)as[s[run equal]].
  rewrite <-(StoredClassArity.universe C M H env cval datum clause syntax member bound cv caps
    (majorLevels major)(majorArgs major)(majorNumIndices major)s found
    ltac:(rewrite name;exact run)parameter_count phi);exact(equal phi).
Qed.
Theorem checked:forall p fuel params ctors rd ms tys table out position major gamma rho,
  ctxNames ctx=InductiveBlocks.memberNames p->
  checkBlockClasses(opsAt mode fuel)env p params ctors=ret(rd,ms)->
  classesNfs(opsAt mode fuel)env p tys table ms=ret out->nth_error out position=Some major->majorMember major=None->
  length gamma=InductiveBlocks.bs_nP p->Sat cval env phi gamma rho->
  Forall(SourceIotaCertificates.Good env model phi(InductiveBlocks.bs_nP p)gamma rho)(majorArgs major)->
  Realized p major rho.
Proof.
  intros p fuel params ctors rd ms tys table out position major gamma rho names run normal selected none depth sat arguments.
  apply(target p major fuel gamma rho names);try assumption.
  - pose proof(ClassOutsideFacts.normal_forms _ _ _ _ _ _ _(ClassOutsideFacts.checked _ _ _ _ _ _ _ run)normal)as facts.
    apply Forall_forall with(x:=major)in facts;[exact facts|eapply nth_error_In;exact selected].
  - pose proof(ClassPinRuns.normal_forms _ _ _ _ _ _ _(ClassPinRuns.checked _ _ _ _ _ _ _ run)normal)as facts.
    apply Forall_forall with(x:=major)in facts;[exact facts|eapply nth_error_In;exact selected].
Qed.
End Parameters.
End SourceSelectedClassParameters.
Print Assumptions SourceSelectedClassParameters.checked.
