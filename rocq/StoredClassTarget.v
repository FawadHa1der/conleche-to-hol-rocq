(** A checked outside class selects an installed recorded family by its
    actual name. Its ordered constructor rows, common parameters and
    universe names come from that same datum and environment lookup. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck ClassSeedInputs
  StoredLfpDatum StoredContainerCoverage StoredConstructorReading StoredConstructorFacts.
Import ListNotations.
Unset Implicit Arguments.
Module StoredClassTarget.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck.
Section Target.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Variables(env:Env)(ctx:NestCtx)(blocks:list(StoredLfpDatum.Data V)).
Hypothesis cover:StoredContainerCoverage.Cover env ctx blocks.
Hypothesis readings:forall datum,In datum blocks->StoredConstructorReading.Holds C M H datum env.
Record Matches(datum:StoredLfpDatum.Data V)(member:nat)(major:TargetMajor):Prop:={
  recorded:In datum blocks;
  bound:member<StoredLfpDatum.members datum;
  name:StoredLfpDatum.member datum member=majorInd major;
  constructor_count:length(majorCtors major)=StoredLfpDatum.constructorCount datum member;
  constructors:forall j cv nf,nth_error(majorCtors major)j=Some(cv,nf)->
    StoredConstructorReading.Entry C M H datum env member j cv(majorNumParams major)nf;
  parameters:forall psi,length(StoredLfpDatum.params datum psi)=majorNumParams major;
  level_parameters:exists lps,
    forall m,m<StoredLfpDatum.members datum->exists cv caps,
      Env_find env(StoredLfpDatum.member datum m)=Some(CIInd cv caps) /\cv_lparams cv=lps
}.
Theorem outside:forall p major,ctxNames ctx=InductiveBlocks.memberNames p->
  ClassSeedInputs.Outside env p major->majorMember major=None->exists datum member,Matches datum member major.
Proof.
  intros p major names checked none;destruct(checked none)as[external[nonquot[count container]]].
  assert(reached:nestContainer ctx(majorInd major)=Some(majorNumParams major,majorCtors major)).
  { rewrite(StoredContainerCoverage.contexts ctx(mkNestCtx[][]0[][]LZero(Env_find env))
      (StoredContainerCoverage.find_matches env ctx blocks cover)(majorInd major));exact container. }
  destruct(StoredContainerCoverage.container_find ctx _ _ _ reached)as[cv[caps found]].
  rewrite(StoredContainerCoverage.find_matches env ctx blocks cover)in found.
  destruct(StoredContainerCoverage.external env ctx blocks cover _ cv caps found
    ltac:(rewrite names;exact external)nonquot)as[datum[recorded'[member[bound' name']]]].
  pose proof(StoredContainerCoverage.block_metadata env ctx blocks cover datum recorded')as metadata.
  pose proof(readings datum recorded')as reading.
  destruct(StoredContainerCoverage.constructors env ctx datum metadata member bound')
    as[np[entries[entry_run[lengths ordered]]]].
  rewrite name',reached in entry_run;inversion entry_run;subst np entries.
  destruct(StoredConstructorFacts.block C M H env ctx datum reading metadata member bound' cv caps
    (majorNumParams major)(majorCtors major)ltac:(rewrite name';exact found)
    ltac:(rewrite name';exact reached))as[lps[common[param_count rest]]].
  exists datum,member;constructor;try assumption.
  - intros j ctor nf selected.
    assert(jbound:j<StoredLfpDatum.constructorCount datum member).
    { rewrite <-lengths;apply nth_error_Some;rewrite selected;discriminate. }
    destruct(StoredConstructorReading.constructors C M H datum env reading member bound' j jbound)
      as[ctor'[np'[nf' stored]]].
    pose proof(StoredConstructorReading.lookup C M H datum env member j ctor' np' nf' stored)as lookup.
    rewrite(ordered j ctor nf selected)in lookup;inversion lookup;subst ctor' np' nf';exact stored.
  - exists lps;exact common.
Qed.
End Target.
End StoredClassTarget.
Print Assumptions StoredClassTarget.outside.
