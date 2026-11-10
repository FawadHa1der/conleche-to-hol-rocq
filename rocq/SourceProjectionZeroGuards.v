(** All zero-universe receiver cases: syntactic Prop uses the actual
    selected projection guard, while a polymorphic zero receiver uses
    the constructor's checked field-universe comparisons. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax LevelCompare BlockParts BlockInstall BlockTail BlockPositivity MajorPreparation
  CheckedZeroDomains SourceProjectionGuards.
Import ListNotations BlockInstallation UniformBlockInstall BlockPositivity.
Unset Implicit Arguments.
Local Opaque UniverseCompare.isEquiv UniverseCompare.leq UniverseCompare.defaultFuel.
Module SourceProjectionZeroGuards.
Module B:=InductiveBlocks.
Theorem selected:forall ops env large sort np fvs idxArgs nf sorts,
  checkStructFieldSortsI ops env(B.levelIsProp sort)large sort np fvs idxArgs nf=ret sorts->
  forall t c lps cty bodies i us,i<nf->
  MajorPreparation.entryFireOk(ProjTable_entry(mkProjTable t lps np c nf sort bodies(structProjGuards cty np nf sorts))i)us=true->
  forall phi,let psi:=UniverseCompare.substFn phi lps us in Level_eval psi sort=0->
  Level_eval psi(nth i sorts LZero)=0 /\
    forall j,j<i->structUsedLater cty np j=true->Level_eval psi(nth j sorts LZero)=0.
Proof.
  intros ops env large sort np fvs idxArgs nf sorts hr t c lps cty bodies i us hi hfire phi psi hz.
  destruct(B.levelIsProp sort)eqn:hp.
  - exact(SourceProjectionGuards.table t c lps np nf sort cty sorts bodies i us hi hp hfire phi).
  - destruct(CheckedZeroDomains.fields ops env large sort np fvs idxArgs nf sorts hr)as[hlen hfields].
    assert(hall:forall j,j<nf->Level_eval psi(nth j sorts LZero)=0).
    { intros j hj;destruct(hfields j(nth j sorts LZero)ltac:(apply nth_error_nth';lia))as[fv[ty[hfv[hinf[hsort hle]]]]].
      pose proof(UniverseCompare.leq_sound _ _ hle psi);lia. }
    split;[apply hall;exact hi|intros;apply hall;lia].
Qed.
End SourceProjectionZeroGuards.
Print Assumptions SourceProjectionZeroGuards.selected.
