(** The outside class's actual source application reads the canonical
    recorded carrier at the preserving universe valuation. Constructed
    named-former support removes the restricted-valuation mismatch. Parameter satisfaction and index fit follow from
    its graded application and stored signature; each tuple uses the
    selected member's own index universe. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck OpenTyping SourceSpines
  HoleMono TupleTower StoredLfpDatum StoredContainerCoverage StoredFormerSyntax StoredConstructorReading
  StoredPresentationVisibility SourceSignedContext ClassOutsideFacts ClassSeedInputs StoredClassTarget
  StoredClassArity StoredClassSelection StoredFamilySelection StoredGroupCoordinates SourcePreservingContainerLeaf
  StoredFormerLevels LevelCompare.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSelectedPreservingLeaf.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck OpenTyping.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(cval:Name->(Name->nat)->V)(ctx:NestCtx).
Hypothesis congruent:forall name phi psi,(forall n,phi n=psi n)->cval name phi=cval name psi.
Variable foundation:SourceSignedContext.Holds C M H env cval ctx.
Let presentations:=StoredPresentationVisibility.presentations C M H env cval
  (SourceSignedContext.recorded C M H env cval ctx foundation).
Let blocks:=StoredContainerCoverage.blocks C M H cval presentations.
Definition values phi d rho xs:=map(interp cval env phi rho)(map(readAt d)xs).
Theorem reading:forall p major phi d rho base indices,
  ctxNames ctx=InductiveBlocks.memberNames p->ClassOutsideFacts.Holds env p major->majorMember major=None->
  length indices=majorNumIndices major->
  WellDenoted cval env phi rho(readAt d(mkAppN(EConst(majorInd major)(majorLevels major))(majorArgs major++indices)))->
  IsTy(interp cval env phi rho(readAt d(mkAppN(EConst(majorInd major)(majorLevels major))(majorArgs major++indices))))->
  exists datum cv caps,
    StoredFamilySelection.select env blocks(majorInd major)=Some datum /\
    StoredClassTarget.Matches C M H env blocks datum(StoredGroupCoordinates.index datum(majorInd major))major /\
    Env_find env(majorInd major)=Some(CIInd cv caps) /\
    length(majorLevels major)=length(cv_lparams cv) /\
    let member:=StoredGroupCoordinates.index datum(majorInd major)in
    let psi:=UniverseCompare.substFn phi(cv_lparams cv)(majorLevels major)in
    let parameters:=HoleMonotonicity.consList(values phi d rho(majorArgs major))base in
    StoredLfpDatum.ParameterSat C M H datum psi parameters /\
    HoleMonotonicity.SpineFit(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi parameters
      (StoredLfpDatum.indexFields datum member psi)(values phi d rho indices) /\
    P.mem C(TupleTowers.tupW C M(StoredLfpDatum.indexLevel datum member psi)(values phi d rho indices))
      (StoredLfpDatum.indices C M H datum psi parameters member) /\
    interp cval env phi rho(readAt d(mkAppN(EConst(majorInd major)(majorLevels major))(majorArgs major++indices)))=
      P.app C M(StoredLfpDatum.carrier C M H datum psi parameters member)
        (TupleTowers.tupW C M(StoredLfpDatum.indexLevel datum member psi)(values phi d rho indices)).
Proof.
  intros p major phi d rho base indices names facts none index_count typed sort.
  destruct(StoredClassSelection.selected C M H env ctx blocks
    (SourceSignedContext.coverage C M H env cval ctx foundation)
    (SourceSignedContext.readings C M H env cval ctx foundation)p major names(proj1 facts)none)
    as[datum[chosen selected]].
  set(member:=StoredGroupCoordinates.index datum(majorInd major))in *.
  pose proof(StoredClassTarget.recorded C M H env blocks datum member major selected)as stored.
  pose proof(StoredClassTarget.bound C M H env blocks datum member major selected)as bound.
  pose proof(StoredClassTarget.name C M H env blocks datum member major selected)as name.
  pose proof(StoredClassTarget.parameters C M H env blocks datum member major selected)as count.
  pose proof(StoredContainerCoverage.clauses C M H cval presentations datum stored)as clause.
  pose proof(SourceSignedContext.syntax C M H env cval ctx foundation datum stored)as syntax.
  pose proof(SourceSignedContext.signatures C M H env cval ctx foundation datum stored)as signature.
  destruct(StoredFormerSyntax.telescope env cval datum syntax member bound)as[cv[caps[found raw]]].
  destruct(proj1 facts none)as[external[nonquot[args container]]].
  destruct(proj2 facts none)as[s[run universe]].
  set(psi:=UniverseCompare.substFn phi(cv_lparams cv)(majorLevels major)).
  assert(params:length(map(readAt d)(majorArgs major))=length(StoredLfpDatum.params datum psi)).
  { rewrite length_map,count;exact args. }
  assert(index_fields:length(map(readAt d)indices)=length(StoredLfpDatum.indexFields datum member psi)).
  { rewrite length_map,index_count.
    exact(proj1(StoredClassArity.instantiated C M H env cval datum clause syntax member bound cv caps
      (majorLevels major)(majorArgs major)(majorNumIndices major)s found
      ltac:(rewrite name;exact run)psi ltac:(rewrite count;exact args))). }
  assert(reading:readAt d(mkAppN(EConst(majorInd major)(majorLevels major))(majorArgs major++indices))=
    mkAppN(EConst(StoredLfpDatum.member datum member)(majorLevels major))
      (map(readAt d)(majorArgs major)++map(readAt d)indices)).
  { rewrite SourceSpines.reading,map_app,name;reflexivity. }
  rewrite reading in typed,sort.
  pose proof(SourcePreservingContainerLeaf.reading C M H env cval datum clause signature member cv caps bound found congruent
    (StoredFormerLevels.named env cval datum(SourceSignedContext.levels C M H env cval ctx foundation datum stored)
      member cv caps bound found)
    phi(majorLevels major)(map(readAt d)(majorArgs major))(map(readAt d)indices)params index_fields rho base typed sort)as leaf.
  exists datum,cv,caps;split;[exact chosen|split;[exact selected|split]].
  - rewrite <-name;exact found.
  - rewrite reading;exact leaf.
Qed.
End Reading.
End SourceSelectedPreservingLeaf.
Print Assumptions SourceSelectedPreservingLeaf.reading.
