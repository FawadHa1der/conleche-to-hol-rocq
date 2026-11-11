(** The actual class checker selects full stored presentations in the
    temporary former environment. Selection preserves one common named
    model, the exact constructor readings and each member's own index
    universe; no outside-class model is supplied by the caller. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics LevelCompare
  BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck ClassOutsideFacts ClassSeedInputs
  StoredLfpDatum StoredContainerCoverage StoredFormerSignature StoredFormerSyntax StoredConstructorReading
  StoredPresentationVisibility SourceSignedContext StoredClassTarget StoredClassArity.
Unset Implicit Arguments.
Module SourceSignedClasses.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck.
Section Classes.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(cval:Name->(Name->nat)->V)(ctx:NestCtx).
Variable foundation:SourceSignedContext.Holds C M H env cval ctx.
Let recorded:=SourceSignedContext.recorded C M H env cval ctx foundation.
Let presentations:=StoredPresentationVisibility.presentations C M H env cval recorded.
Let blocks:=StoredContainerCoverage.blocks C M H cval presentations.
Theorem target:forall p major,ctxNames ctx=InductiveBlocks.memberNames p->
  ClassOutsideFacts.Holds env p major->majorMember major=None->exists datum member,
  StoredClassTarget.Matches C M H env blocks datum member major /\
  StoredLfpDatum.Clause C M H datum cval /\StoredFormerSignature.Holds C M H datum cval /\
  StoredFormerSyntax.Holds env cval datum /\StoredConstructorReading.Holds C M H datum env /\
  (forall psi,majorNumIndices major=length(StoredLfpDatum.indexFields datum member psi)) /\
  forall cv caps,Env_find env(majorInd major)=Some(CIInd cv caps)->forall phi,
    StoredLfpDatum.level datum(UniverseCompare.substFn phi(cv_lparams cv)(majorLevels major))=
      Level_eval phi(InductiveBlocks.bs_resSort p).
Proof.
  intros p major names facts none.
  destruct(StoredClassTarget.outside C M H env ctx blocks
    (SourceSignedContext.coverage C M H env cval ctx foundation)
    (SourceSignedContext.readings C M H env cval ctx foundation)p major names(proj1 facts)none)
    as[datum[member selected]].
  pose proof(StoredClassTarget.recorded C M H env blocks datum member major selected)as stored.
  pose proof(StoredClassTarget.bound C M H env blocks datum member major selected)as bound.
  pose proof(StoredClassTarget.name C M H env blocks datum member major selected)as name.
  pose proof(StoredClassTarget.parameters C M H env blocks datum member major selected)as count.
  pose proof(StoredContainerCoverage.clauses C M H cval presentations datum stored)as clause.
  pose proof(SourceSignedContext.syntax C M H env cval ctx foundation datum stored)as syntax.
  destruct(proj2 facts none)as[s[run universe]].
  destruct(proj1 facts none)as[external[nonquot[args container]]].
  exists datum,member;split;[exact selected|split;[exact clause|split]].
  - exact(SourceSignedContext.signatures C M H env cval ctx foundation datum stored).
  - split;[exact syntax|split;[exact(SourceSignedContext.readings C M H env cval ctx foundation datum stored)|split]].
    + intro psi;destruct(StoredFormerSyntax.telescope env cval datum syntax member bound)as[cv[caps[lookup shape]]].
      exact(proj1(StoredClassArity.instantiated C M H env cval datum clause syntax member bound cv caps
        (majorLevels major)(majorArgs major)(majorNumIndices major)s lookup
        ltac:(rewrite name;exact run)psi ltac:(rewrite count;exact args))).
    + intros cv caps lookup phi;rewrite <-(StoredClassArity.universe C M H env cval datum clause syntax
        member bound cv caps(majorLevels major)(majorArgs major)(majorNumIndices major)s
        ltac:(rewrite name;exact lookup)ltac:(rewrite name;exact run)
        ltac:(intro psi;rewrite count;exact args)phi);exact(universe phi).
Qed.
Theorem checked:forall ops p params ctors rd ms tys table out,
  ctxNames ctx=InductiveBlocks.memberNames p->
  checkBlockClasses ops env p params ctors=ret(rd,ms)->
  classesNfs ops env p tys table ms=ret out->forall position major,
  nth_error out position=Some major->majorMember major=None->exists datum member,
  StoredClassTarget.Matches C M H env blocks datum member major /\
  StoredLfpDatum.Clause C M H datum cval /\StoredFormerSignature.Holds C M H datum cval /\
  StoredFormerSyntax.Holds env cval datum /\StoredConstructorReading.Holds C M H datum env /\
  (forall psi,majorNumIndices major=length(StoredLfpDatum.indexFields datum member psi)) /\
  forall cv caps,Env_find env(majorInd major)=Some(CIInd cv caps)->forall phi,
    StoredLfpDatum.level datum(UniverseCompare.substFn phi(cv_lparams cv)(majorLevels major))=
      Level_eval phi(InductiveBlocks.bs_resSort p).
Proof.
  intros ops p params ctors rd ms tys table out names run normal position major selected none.
  apply(target p major names);[|exact none].
  pose proof(ClassOutsideFacts.normal_forms _ _ _ _ _ _ _
    (ClassOutsideFacts.checked _ _ _ _ _ _ _ run)normal)as facts.
  apply Forall_forall with(x:=major)in facts;[exact facts|eapply nth_error_In;exact selected].
Qed.
End Classes.
End SourceSignedClasses.
Print Assumptions SourceSignedClasses.checked.
