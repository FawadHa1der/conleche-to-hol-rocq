(** The generator's recursive-field binder count agrees with the retained
    positivity path. Opening and field renaming cannot turn a restored
    member leaf into another Pi binder. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor
  ReplacementSpines CrestReturnFacts TelescopeRecursiveCalls RestoredTelescopeSyntax RestoredRecursivePath.
Import ListNotations.
Unset Implicit Arguments.
Module RecursivePathCount.
Import BlockInstallation BlockPositivity BlockRecursors RestoredTelescopeSyntax.
Definition count e:=length(fst(InductiveBlocks.piBinders e)).
Lemma count_forall:forall a b,count(EForall a b)=S(count b).
Proof. intros;unfold count;cbn[InductiveBlocks.piBinders];destruct(InductiveBlocks.piBinders b);reflexivity. Qed.
Lemma count_instantiate_fvar:forall e d n ty,count(instantiate1 e(EFVar n ty)d)=count e.
Proof.
  induction e;intros d v ty;try reflexivity.
  - cbn[instantiate1];destruct(n=?d);[reflexivity|destruct(d <? n);reflexivity].
  - cbn[instantiate1];rewrite !count_forall,IHe2;reflexivity.
Qed.
Theorem open_count:forall n e d xs leaf,openPisAtFvars n e d=Some(xs,leaf)->count e=n+count leaf.
Proof.
  induction n;intros e d xs leaf hr;cbn[openPisAtFvars]in hr.
  - inversion hr;reflexivity.
  - destruct e;try discriminate;destruct(openPisAtFvars n(instantiate1 e2(EFVar d e1)0)(S d))as[[ys rest]|]eqn:ho;try discriminate.
    inversion hr;subst;rewrite count_forall;pose proof(IHn _ _ _ _ ho)as hc;rewrite count_instantiate_fvar in hc;simpl;lia.
Qed.
Lemma head_const_count:forall e c us,getAppFn e=EConst c us->count e=0.
Proof. intros e c us he;destruct e;try discriminate;reflexivity. Qed.
Theorem imagesAfter_below:forall xs f ds i,i<ds->imagesAfter f ds xs i=f i.
Proof.
  induction xs as[|x xs ih];intros f ds i hi;[reflexivity|cbn[imagesAfter];rewrite ih by lia;unfold update].
  assert(hb:(i=?ds)=false)by(apply Nat.eqb_neq;lia);rewrite hb;reflexivity.
Qed.
Lemma replaced_member_head:forall leaf i ty f c us ps,getAppFn leaf=EFVar i ty->f i=Some(mkAppN(EConst c us)ps)->
  getAppFn(replaceFVars f leaf)=EConst c us.
Proof.
  intros leaf i ty f c us ps hh hf;rewrite <-(mkAppN_getApp leaf),CrestReturnFacts.replaceFVars_apps,hh.
  cbn[replaceFVars];rewrite hf,!ReplacementSpines.getAppFn_apps;reflexivity.
Qed.
Theorem restored_path_count:forall ctx ids ds nf fs leaf t,
  TelescopeRecursiveCalls.LeafPath ctx ids ds nf fs leaf t->ctxNumParams ctx+t<ds->
  forall f(dt:nat)c us ps,ClosedImages f->f(ctxNumParams ctx+t)=Some(mkAppN(EConst c us)ps)->
  count(replaceFVars f nf)=length fs.
Proof.
  intros ctx ids ds nf fs leaf t hp hdep f dt c us ps hc hf.
  pose proof(RestoredRecursivePath.leafPath_open _ _ _ _ _ _ _ hp f dt hc)as ho.
  pose proof(open_count _ _ _ _ _ ho)as hcount.
  destruct hp as[_[_[[ty hh]hrest]]].
  assert(hhead:getAppFn(replaceFVars(imagesAfter f ds(RestoredRecursivePath.restoredVars f ds dt fs))leaf)=EConst c us).
  { eapply replaced_member_head;[exact hh|rewrite imagesAfter_below by exact hdep;exact hf]. }
  rewrite(head_const_count _ _ _ hhead)in hcount;lia.
Qed.
End RecursivePathCount.
Print Assumptions RecursivePathCount.restored_path_count.
