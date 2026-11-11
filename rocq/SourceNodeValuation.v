(** The read-back's actual valuation: the fitted prefix's parameters,
    followed by the read-back values of all root and nested holes. Its
    substitution law is derived by indexing this concrete value list. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockPositivity OpenTyping HoleMono BlockParameterValues CtorReturn
  FreeReplacementReading GeneratedPrefixClosed SourceNodeReadback.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNodeValuation.
Import BlockPositivity OpenTyping.
Section Valuation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat)(ctx:NestCtx)(base:nat->V)(xs:list V).
Definition imageValue occ i:=interp cval env phi(HoleMonotonicity.consList xs base)
  (readAt(length xs)(SourceNodeReadback.image ctx occ i)).
Definition holeValues occ:=map(fun i=>imageValue occ(ctxNumParams ctx+i))
  (seq 0(hiAt ctx(length occ)-ctxNumParams ctx)).
Definition values occ:=firstn(ctxNumParams ctx)xs++holeValues occ.
Definition trueVal occ:=HoleMonotonicity.consList(values occ)base.
Lemma values_length:forall occ,ctxNumParams ctx<=length xs->length(values occ)=hiAt ctx(length occ).
Proof.
  intros occ bound;unfold values,holeValues;rewrite length_app,length_firstn,length_map,length_seq,Nat.min_l by exact bound.
  unfold hiAt;lia.
Qed.
Lemma parameter_value:forall occ i,ctxNumParams ctx<=length xs->i<ctxNumParams ctx->
  imageValue occ i=nth i xs(P.pt C M).
Proof.
  intros occ i bound low;unfold imageValue,SourceNodeReadback.image.
  assert((i<?ctxNumParams ctx)=true)by(apply Nat.ltb_lt;exact low);rewrite H0.
  cbn[readAt closeN interp];replace(0+(length xs-1-i))with(length xs-1-i)by lia.
  apply BlockParameterValues.consList_nth;lia.
Qed.
Lemma trueVal_image:forall occ i,ctxNumParams ctx<=length xs->i<hiAt ctx(length occ)->
  trueVal occ(hiAt ctx(length occ)-1-i)=imageValue occ i.
Proof.
  intros occ i bound high;unfold trueVal;rewrite <-(values_length occ bound).
  rewrite(BlockParameterValues.consList_nth V(values occ)base(P.pt C M)i ltac:(rewrite values_length by exact bound;exact high)).
  unfold values;destruct(i<?ctxNumParams ctx)eqn:low.
  - apply Nat.ltb_lt in low;rewrite app_nth1 by(rewrite length_firstn,Nat.min_l by exact bound;exact low).
    rewrite nth_firstn;assert((i<?ctxNumParams ctx)=true)by(apply Nat.ltb_lt;exact low);rewrite H0.
    symmetry;apply parameter_value;assumption.
  - apply Nat.ltb_ge in low;rewrite app_nth2 by(rewrite length_firstn,Nat.min_l by exact bound;lia).
    rewrite length_firstn,Nat.min_l by exact bound;unfold holeValues.
    rewrite(@nth_indep V _ _ (P.pt C M)(imageValue occ(ctxNumParams ctx+0)))
      by(rewrite length_map,length_seq;unfold hiAt in *;lia).
    rewrite (@map_nth nat V (fun j=>imageValue occ(ctxNumParams ctx+j))
      (seq 0(hiAt ctx(length occ)-ctxNumParams ctx)) 0 (i-ctxNumParams ctx)).
    rewrite seq_nth by(unfold hiAt in *;lia).
    replace(ctxNumParams ctx+(0+(i-ctxNumParams ctx)))with i by lia;reflexivity.
Qed.
Theorem image_law:forall occ,ctxNumParams ctx<=length xs->
  FreeVariableReplacementReading.FreeImageLaw cval env phi(nestHoleImg ctx occ)
    (hiAt ctx(length occ))(length xs)(trueVal occ)(HoleMonotonicity.consList xs base).
Proof.
  intros occ bound i high;rewrite trueVal_image by assumption.
  destruct(i<?ctxNumParams ctx)eqn:low.
  - apply Nat.ltb_lt in low;rewrite SourceNodeReadback.below_parameters by exact low.
    unfold imageValue,SourceNodeReadback.image;assert((i<?ctxNumParams ctx)=true)by(apply Nat.ltb_lt;exact low).
    rewrite H0;cbn[readAt closeN interp];reflexivity.
  - apply Nat.ltb_ge in low;destruct(SourceNodeReadback.hole_present ctx occ i low high)as[e found].
    rewrite found;unfold imageValue,SourceNodeReadback.image.
    assert((i<?ctxNumParams ctx)=false)by(apply Nat.ltb_ge;exact low);rewrite H0,found;reflexivity.
Qed.
Theorem readback_value:forall occ e,ctxNumParams ctx<=length xs->
  Forall GeneratedPrefixClosed.Closed(ctxParams ctx)->SourceNodeReadback.ClosedStack occ->
  fvarRange e<=hiAt ctx(length occ)->bvarBound e=0->
  interp cval env phi(HoleMonotonicity.consList xs base)(readAt(length xs)(SourceNodeReadback.readback ctx occ e))=
  interp cval env phi(trueVal occ)(readAt(hiAt ctx(length occ))e).
Proof.
  intros occ e bound parameters stack scoped closed.
  apply FreeVariableReplacementReading.replaceFVars_readAt;
    [exact(SourceNodeReadback.holes_closed ctx parameters occ stack)|apply image_law;exact bound|exact scoped|exact closed].
Qed.
End Valuation.
End SourceNodeValuation.
Print Assumptions SourceNodeValuation.readback_value.
