(** The outside class uses the canonical stored presentation chosen by
    its mutual-member list, shared with the positivity walk. Its metadata
    are reconstructed at that selected datum, not transferred between
    potentially different operators merely because their names agree. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax BlockParts BlockInstall BlockPositivity
  BlockRecursor BlockRecCheck ClassSeedInputs StoredLfpDatum StoredContainerCoverage StoredConstructorReading
  StoredConstructorFacts StoredClassTarget StoredFamilySelection StoredGroupCoordinates.
Import ListNotations.
Unset Implicit Arguments.
Module StoredClassSelection.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck.
Section Selection.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Variables(env:Env)(ctx:NestCtx)(blocks:list(StoredLfpDatum.Data V)).
Hypothesis cover:StoredContainerCoverage.Cover env ctx blocks.
Hypothesis readings:forall datum,In datum blocks->StoredConstructorReading.Holds C M H datum env.
Theorem named:forall major datum member,
  In datum blocks->member<StoredLfpDatum.members datum->StoredLfpDatum.member datum member=majorInd major->
  targetCtorsOf env(majorInd major)=Some(majorNumParams major,majorCtors major)->
  StoredClassTarget.Matches C M H env blocks datum member major.
Proof.
  intros major datum member recorded bound name container.
  assert(reached:nestContainer ctx(majorInd major)=Some(majorNumParams major,majorCtors major)).
  { rewrite(StoredContainerCoverage.contexts ctx(mkNestCtx[][]0[][]LZero(Env_find env))
      (StoredContainerCoverage.find_matches env ctx blocks cover)(majorInd major));exact container. }
  destruct(StoredContainerCoverage.container_find ctx _ _ _ reached)as[cv[caps found]].
  rewrite(StoredContainerCoverage.find_matches env ctx blocks cover)in found.
  pose proof(StoredContainerCoverage.block_metadata env ctx blocks cover datum recorded)as metadata.
  pose proof(readings datum recorded)as reading.
  destruct(StoredContainerCoverage.constructors env ctx datum metadata member bound)
    as[np[entries[entry_run[lengths ordered]]]].
  rewrite name,reached in entry_run;inversion entry_run;subst np entries.
  destruct(StoredConstructorFacts.block C M H env ctx datum reading metadata member bound cv caps
    (majorNumParams major)(majorCtors major)ltac:(rewrite name;exact found)
    ltac:(rewrite name;exact reached))as[lps[common[param_count rest]]].
  constructor;try assumption.
  - intros j ctor nf selected.
    assert(jbound:j<StoredLfpDatum.constructorCount datum member).
    { rewrite <-lengths;apply nth_error_Some;rewrite selected;discriminate. }
    destruct(StoredConstructorReading.constructors C M H datum env reading member bound j jbound)
      as[ctor'[np'[nf' stored]]].
    pose proof(StoredConstructorReading.lookup C M H datum env member j ctor' np' nf' stored)as lookup.
    rewrite(ordered j ctor nf selected)in lookup;inversion lookup;subst ctor' np' nf';exact stored.
  - exists lps;exact common.
Qed.
Theorem selected:forall p major,ctxNames ctx=InductiveBlocks.memberNames p->
  ClassSeedInputs.Outside env p major->majorMember major=None->exists datum,
  StoredFamilySelection.select env blocks(majorInd major)=Some datum /\
  StoredClassTarget.Matches C M H env blocks datum(StoredGroupCoordinates.index datum(majorInd major))major.
Proof.
  intros p major names checked none;destruct(checked none)as[external[nonquot[count container]]].
  destruct(StoredContainerCoverage.container_find(mkNestCtx[][]0[][]LZero(Env_find env))_ _ _ container)
    as[cv[caps found]].
  destruct(StoredFamilySelection.covered env ctx blocks cover
    (fun datum recorded=>StoredConstructorReading.names C M H datum env(readings datum recorded))
    (majorInd major)cv caps found ltac:(rewrite names;exact external)nonquot)
    as[datum[chosen[recorded[bound name]]]].
  exists datum;split;[exact chosen|exact(named major datum _ recorded bound name container)].
Qed.
End Selection.
End StoredClassSelection.
Print Assumptions StoredClassSelection.selected.
