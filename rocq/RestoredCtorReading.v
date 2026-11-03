(** Restoring member holes to installed constants preserves the retained
    constructor reading in an actual recursor-prefix frame. Parameter slots
    are read at the target depth; member values come from their named former
    assignments. The source and target frame depths may differ. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics SpineModel
  BlockInstall BlockPositivity OpenSyntaxFacts OpenTyping FlatPosMono FlatPosAcc HoleMono HoleFrame
  FieldWalkFacts FieldInvariants U4Slots FlatBlockAccess CtorDataExtraction FlatRecordedData FreeReplacementReading.
Import ListNotations.
Unset Implicit Arguments.
Module RestoredCtorReading.
Import BlockInstallation BlockPositivity OpenSyntaxFacts OpenTyping FlatPositivityMono.
Lemma apps_bvar_closed:forall es f,bvarBound f=0->(forall e,In e es->bvarBound e=0)->bvarBound(mkAppN f es)=0.
Proof.
  induction es as[|e es ih];intros f hf hs;[exact hf|cbn[mkAppN];apply ih;[simpl;rewrite hf,hs by(left;reflexivity);reflexivity|intros;apply hs;right;assumption]].
Qed.
Lemma closed_telescope_scope:forall fs dep rest,ConstructorU4Slots.FieldsScoped dep fs->Scoped(dep+length fs)rest->
  Scoped dep(closeTelescope fs dep rest).
Proof.
  induction fs as[|f fs ih];intros dep rest hfs hr;[simpl;rewrite Nat.add_0_r in hr;exact hr|].
  destruct hfs as[[hf hb]hfs].
  assert(hrest:Scoped(S dep)(closeTelescope fs(S dep)rest))by(apply ih;[exact hfs|replace(S dep+length fs)with(dep+length(f::fs))by(simpl;lia);exact hr]).
  destruct hrest as[hff hbb];destruct(FlatPositivityAcc.abstract1_bounds _ dep 0 hff ltac:(lia))as[haf hab].
  unfold Scoped;cbn[closeTelescope fvarRange bvarBound];split;lia.
Qed.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat)(ctx:NestCtx)
  (u:nat->nat)(ids:nat->list Expr)(params:nat->V)(candidate:nat->V)(depth:nat)(target:nat->V).
Local Abbreviation k:=(length(ctxNames ctx)).
Local Abbreviation source:=(MemberHoleFrames.frame C M H cval env phi k u ids params candidate).
Hypothesis params_closed:forall e,In e(ctxParams ctx)->bvarBound e=0.
Hypothesis parameter_slots:forall i,i<ctxNumParams ctx->target(depth-1-i)=params(ctxNumParams ctx-1-i).
Hypothesis former_values:forall m c,nth_error(ctxNames ctx)m=Some c->
  SpineModel.apps(interp cval env phi target(EConst c(map LParam(ctxLps ctx))))
    (map(fun e=>interp cval env phi target(readAt depth e))(ctxParams ctx))=
  MemberHoleFrames.holeVal C M H cval env phi u ids params candidate m.
Theorem hole_images_closed:forall i e,nestHoleImg ctx[]i=Some e->bvarBound e=0.
Proof.
  intros i e hi;cbn[nestHoleImg]in hi;destruct((ctxNumParams ctx <=? i)&&(i <? hiAt ctx 0));[|discriminate].
  inversion hi;subst e;apply apps_bvar_closed;[reflexivity|exact params_closed].
Qed.
Theorem image_law:FreeVariableReplacementReading.FreeImageLaw cval env phi(nestHoleImg ctx[])(hiAt ctx 0)depth source target.
Proof.
  intros i hi;cbn[nestHoleImg];destruct((ctxNumParams ctx <=? i)&&(i <? hiAt ctx 0))eqn:hm.
  - apply andb_true_iff in hm as[hl hh];apply Nat.leb_le in hl;apply Nat.ltb_lt in hh.
    assert(hidx:i-ctxNumParams ctx<k)by(unfold hiAt in hh;lia).
    assert(hname:nth_error(ctxNames ctx)(i-ctxNumParams ctx)=Some(nth(i-ctxNumParams ctx)(ctxNames ctx)NAnon))by(apply nth_error_nth';exact hidx).
    unfold readAt;rewrite closeN_mkAppN,SpineModel.interp_apps,map_map;cbn[closeN].
    pose proof(former_values _ _ hname)as hvalue;unfold readAt in hvalue;rewrite hvalue.
    replace(hiAt ctx 0-1-i)with(k-1-(i-ctxNumParams ctx))by(unfold hiAt;lia).
    symmetry;apply MemberHoleFrames.frame_hole;exact hidx.
  - assert(hparam:i<ctxNumParams ctx).
    { destruct(ctxNumParams ctx <=? i)eqn:hl;[|apply Nat.leb_gt in hl;exact hl].
      assert(hb:(i <? hiAt ctx 0)=true)by(apply Nat.ltb_lt;exact hi);rewrite hb in hm;discriminate. }
    rewrite parameter_slots by exact hparam;rewrite MemberHoleFrames.frame_param by(unfold hiAt;lia);f_equal;unfold hiAt;lia.
Qed.
Theorem restore_read:forall e,Scoped(hiAt ctx 0)e->
  interp cval env phi target(readAt depth(replaceFVars(nestHoleImg ctx[])e))=
  interp cval env phi source(readAt(hiAt ctx 0)e).
Proof.
  intros e[he hb];apply FreeVariableReplacementReading.replaceFVars_readAt;
    [exact hole_images_closed|exact image_law|exact he|exact hb].
Qed.
Theorem datum_record_read:forall ops holes ca out d,
  ConstructorDataExtraction.DatumMatches ops env ctx holes ca out d->
  WhnfTypeReading cval env phi ops->Scoped(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d)->
  interp cval env phi target(readAt depth(nfType(FlatRecordedData.record ctx ca d)))=
  interp cval env phi source(readAt(hiAt ctx 0)
    (closeTelescope(FlatBlockAccessibility.datumNormals d)(hiAt ctx 0)(FlatBlockAccessibility.datumResult d))).
Proof.
  intros ops holes ca out d[[hdr hguards]hrest]hwh hs;apply restore_read.
  destruct(ConstructorFieldInvariants.fieldsD_scoped C M H cval env phi ops ctx [] hwh _ _ _ _ _ _ _ hdr hs)as[_[hfields hleaf]].
  destruct(ConstructorFieldWalk.fieldsD_lengths ops env ctx [] _ _ _ _ _ _ _ hdr)as[_[_ hlen]].
  apply closed_telescope_scope;[exact hfields|rewrite hlen;exact hleaf].
Qed.
End Reading.
End RestoredCtorReading.
Print Assumptions RestoredCtorReading.datum_record_read.
