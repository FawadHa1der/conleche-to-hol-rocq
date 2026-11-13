(** Exact constructor list order follows from stored block metadata and
    actual environment lookup. It does not follow from carrier fitting
    or equality of semantic injections. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall BlockPositivity BlockRecursor
  StoredLfpDatum StoredContainerCoverage.
Import ListNotations.
Unset Implicit Arguments.
Module SourceClassConstructorEntries.
Import BlockInstallation BlockPositivity BlockRecursors.
Theorem checked:forall V env ctx(datum:StoredLfpDatum.Data V),
  StoredContainerCoverage.BlockOk env ctx datum->forall major m,
  m<StoredLfpDatum.members datum->StoredLfpDatum.member datum m=majorInd major->
  nestContainer ctx(majorInd major)=Some(majorNumParams major,majorCtors major)->
  length(majorCtors major)=StoredLfpDatum.constructorCount datum m /\
  forall j cv np nf,j<StoredLfpDatum.constructorCount datum m->
  Env_find env(StoredLfpDatum.constructorName datum m j)=Some(CICtor cv np nf)->
  nth_error(majorCtors major)j=Some(cv,nf).
Proof.
  intros V env ctx datum metadata major m bound name container.
  destruct(StoredContainerCoverage.constructors env ctx datum metadata m bound)
    as[np[entries[reached[count ordered]]]].
  rewrite name,container in reached;inversion reached;subst np entries.
  split;[exact count|].
  intros j cv np nf selected found.
  assert(jbound:j<length(majorCtors major))by(rewrite count;exact selected).
  destruct(nth_error(majorCtors major)j)as[[cv' nf']|]eqn:entry.
  - pose proof(ordered j cv' nf' entry)as same;rewrite found in same;inversion same;reflexivity.
  - apply nth_error_None in entry;exact(False_rect _ (Nat.lt_irrefl _ (Nat.lt_le_trans _ _ _ jbound entry))).
Qed.
End SourceClassConstructorEntries.
Print Assumptions SourceClassConstructorEntries.checked.
