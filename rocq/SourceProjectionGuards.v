(** The actual projection guard joins the selected field's universe with
    the universes of preceding fields used later. When a Prop structure
    projection fires, each such universe is zero at the runtime levels. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax LevelCompare BlockParts BlockPositivity BlockTail MajorPreparation.
Import ListNotations.
Unset Implicit Arguments.
Local Opaque UniverseCompare.defaultFuel UniverseCompare.leq UniverseCompare.isEquiv.
Module SourceProjectionGuards.
Import BlockPositivity UniformBlockInstall.
Module B:=InductiveBlocks.
Definition join cty np sorts acc j:=if structUsedLater cty np j then LMax acc(nth j sorts LZero)else acc.
Lemma lower:forall js cty np sorts phi acc,
  Level_eval phi acc<=Level_eval phi(fold_left(join cty np sorts)js acc).
Proof.
  induction js;intros;cbn[fold_left];[lia|].
  eapply Nat.le_trans;[|apply IHjs].
  unfold join;destruct(structUsedLater cty np a);cbn[Level_eval];lia.
Qed.
Lemma member:forall js cty np sorts phi acc j,In j js->structUsedLater cty np j=true->
  Level_eval phi(nth j sorts LZero)<=Level_eval phi(fold_left(join cty np sorts)js acc).
Proof.
  induction js;intros cty np sorts phi acc j hin hj;[contradiction|].
  destruct hin as[<-|hin];cbn[fold_left].
  - eapply Nat.le_trans;[|apply lower].
    unfold join;rewrite hj;cbn[Level_eval];lia.
  - exact(IHjs cty np sorts phi(join cty np sorts acc a)j hin hj).
Qed.
Lemma sequence:forall(f:nat->Level)n start i,i<n->nth i(map f(seq start n))LZero=f(start+i).
Proof.
  intros f n;induction n;intros start[|i]hi;try lia;cbn[seq map nth];[rewrite Nat.add_0_r;reflexivity|].
  rewrite IHn by lia;f_equal;lia.
Qed.
Theorem zero:forall cty np nf sorts i phi,i<nf->
  Level_eval phi(nth i(structProjGuards cty np nf sorts)LZero)=0->
  Level_eval phi(nth i sorts LZero)=0 /\forall j,j<i->structUsedLater cty np j=true->Level_eval phi(nth j sorts LZero)=0.
Proof.
  intros cty np nf sorts i phi hi hz;unfold structProjGuards in hz;rewrite sequence in hz by exact hi;
    cbn[Nat.add]in hz;fold(join cty np sorts)in hz.
  split.
  - pose proof(lower(seq 0 i)cty np sorts phi(nth i sorts LZero));lia.
  - intros j hj hu;pose proof(member(seq 0 i)cty np sorts phi(nth i sorts LZero)j ltac:(apply in_seq;lia)hu);lia.
Qed.
Theorem fire_prop:forall entry us,B.levelIsProp(pe_structSort entry)=true->
  MajorPreparation.entryFireOk entry us=true->forall phi,
  Level_eval(UniverseCompare.substFn phi(pe_levelParams entry)us)(pe_fieldSort entry)=0.
Proof.
  intros entry us hp hr phi;unfold MajorPreparation.entryFireOk in hr.
  change(negb(B.levelIsProp(pe_structSort entry))||MajorPreparation.positiveVerdict
    (UniverseCompare.isEquiv(UniverseCompare.subst(pe_levelParams entry)us(pe_fieldSort entry))LZero)=true)in hr.
  rewrite hp in hr;cbn[negb orb MajorPreparation.positiveVerdict]in hr.
  destruct(UniverseCompare.isEquiv(UniverseCompare.subst(pe_levelParams entry)us(pe_fieldSort entry))LZero)as[[|]|]eqn:he;try discriminate.
  pose proof(UniverseCompare.isEquiv_sound _ _ he phi)as hz;rewrite UniverseCompare.eval_subst in hz;exact hz.
Qed.
Theorem table:forall t c lps np nf sort cty sorts bodies i us,
  i<nf->B.levelIsProp sort=true->
  MajorPreparation.entryFireOk(ProjTable_entry(mkProjTable t lps np c nf sort bodies(structProjGuards cty np nf sorts))i)us=true->
  forall phi,let psi:=UniverseCompare.substFn phi lps us in
  Level_eval psi(nth i sorts LZero)=0 /\forall j,j<i->structUsedLater cty np j=true->Level_eval psi(nth j sorts LZero)=0.
Proof.
  intros t c lps np nf sort cty sorts bodies i us hi hp hr phi;apply(zero cty np nf sorts i _ hi).
  exact(fire_prop(ProjTable_entry(mkProjTable t lps np c nf sort bodies(structProjGuards cty np nf sorts))i)us hp hr phi).
Qed.
End SourceProjectionGuards.
Print Assumptions SourceProjectionGuards.table.
