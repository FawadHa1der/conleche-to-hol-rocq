(** The class field checks compare erased annotations, not arbitrary
    semantic assumptions. Erasure becomes exact equality after closeN;
    the run inversions retain every checked Pi domain, index and class-key
    comparison used to match generated induction hypotheses. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  OpenSyntaxFacts OpenTyping CtorCheckFacts.
Import ListNotations.
Unset Implicit Arguments.
Module ClassFieldFacts.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck OpenSyntaxFacts OpenTyping.
Theorem erased_close:forall e d k,closeN d k(eraseFVarTys e)=closeN d k e.
Proof.
  induction e;intros d k;unfold eraseFVarTys in *;cbn[replaceFVars closeN];try reflexivity;
    try(rewrite IHe);try(rewrite IHe1);try(rewrite IHe2);try(rewrite IHe3);reflexivity.
Qed.
Lemma erased_map_close:forall xs d k,map(closeN d k)(map eraseFVarTys xs)=map(closeN d k)xs.
Proof. intros xs d k;rewrite map_map;apply map_ext;intro e;apply erased_close. Qed.
Theorem erased_list_read:forall xs ys,exprListEq(map eraseFVarTys xs)(map eraseFVarTys ys)=true->
  forall d k,map(closeN d k)xs=map(closeN d k)ys.
Proof.
  intros xs ys he d k;apply ConstructorCheckFacts.exprListEq_sound in he.
  rewrite <-(erased_map_close xs d k),<-(erased_map_close ys d k),he;reflexivity.
Qed.
Theorem targetK53_parts:forall ops env p tys mc tele majDom f,
  targetK53 ops env p tys mc tele majDom f=ret true->exists teleW leafW n us vs,
    InductiveBlocks.stripPis(length tele)f=Some(teleW,leafW) /\
    getAppFn leafW=EConst n us /\ getAppFn majDom=EConst n vs /\
    exprListEq(map eraseFVarTys teleW)(map eraseFVarTys tele)=true /\
    length(getAppArgs leafW)=length(getAppArgs majDom) /\
    exprListEq(map eraseFVarTys(skipn(majorNumParams mc)(getAppArgs leafW)))
      (map eraseFVarTys(skipn(majorNumParams mc)(getAppArgs majDom)))=true /\
    nestOcc(InductiveBlocks.memberNames p)0 0(mkAppN(EConst n us)(firstn(majorNumParams mc)(getAppArgs leafW)))=true /\
    targetClassMatch ops env p tys(majorOpeners mc)(majorLevels mc)(majorArgs mc)us
      (firstn(majorNumParams mc)(getAppArgs leafW))=ret true.
Proof.
  intros ops env p tys mc tele majDom f hr;unfold targetK53 in hr.
  destruct(InductiveBlocks.stripPis(length tele)f)as[[teleW leafW]|]eqn:hs;try discriminate.
  destruct(exprListEq(map eraseFVarTys teleW)(map eraseFVarTys tele))eqn:htele;cbn[negb]in hr;try discriminate.
  destruct(getAppFn leafW)eqn:hleaf;try discriminate;destruct(getAppFn majDom)eqn:hmajor;try discriminate.
  match type of hr with context[if ?b then _ else _]=>destruct b eqn:hb end;try discriminate.
  apply andb_true_iff in hb as[hb hocc];apply andb_true_iff in hb as[hb hidx];apply andb_true_iff in hb as[hn hlen].
  apply Name_eqb_eq in hn;apply Nat.eqb_eq in hlen;subst n0.
  exists teleW,leafW,n,l,l0;repeat split;assumption||reflexivity.
Qed.
Theorem targetK53_read:forall ops env p tys mc tele majDom f,
  targetK53 ops env p tys mc tele majDom f=ret true->exists teleW leafW,
    InductiveBlocks.stripPis(length tele)f=Some(teleW,leafW) /\
    forall d k,map(closeN d k)teleW=map(closeN d k)tele /\
      map(closeN d k)(skipn(majorNumParams mc)(getAppArgs leafW))=
        map(closeN d k)(skipn(majorNumParams mc)(getAppArgs majDom)).
Proof.
  intros ops env p tys mc tele majDom f hr.
  destruct(targetK53_parts _ _ _ _ _ _ _ _ hr)as[teleW[leafW[n[us[vs hparts]]]]].
  destruct hparts as[hs[hh[hm[ht[hl[hi hrest]]]]]].
  exists teleW,leafW;split;[exact hs|intros d k;split;apply erased_list_read;assumption].
Qed.
Theorem classNodesAgree_rows:forall ops env p tys mc tele leaf fvs i es,
  classNodesAgree ops env p tys mc tele leaf fvs i es=ret tt->forall e,In e es->exists ws f,
    targetPiDomsWith fvs(nfType e)=Some ws /\ nth_error ws i=Some f /\ targetK53 ops env p tys mc tele leaf f=ret true.
Proof.
  intros ops env p tys mc tele leaf fvs i es;induction es as[|e es ih];intros hr e0 he;[contradiction|].
  cbn[classNodesAgree]in hr;apply bind_ok in hr as[f[hf hr]];apply bind_ok in hr as[ok[hk hr]];apply bind_ok in hr as[[] [hg hr]].
  apply guard_ok in hg as[hg _];subst ok;apply unwrap_ok in hf;destruct he as[<-|he].
  - destruct(targetPiDomsWith fvs(nfType e))as[ws|]eqn:hw;[exists ws,f;auto|destruct i;discriminate].
  - exact(ih hr e0 he).
Qed.
Theorem classFieldsAgree_rows:forall ops env p tys ms fvs es i ks,
  classFieldsAgree ops env p tys ms fvs es i ks=ret tt->forall j t tele,nth_error ks j=Some(FieldRecursive t tele)->
  exists doms leaf,InductiveBlocks.stripPis tele(fvarTypeD(nth(i+j)fvs defaultExpr))=Some(doms,leaf) /\
    classLeafAt(nth t ms defaultMajor)leaf=true /\ classNodesAgree ops env p tys(nth t ms defaultMajor)doms leaf fvs(i+j)es=ret tt.
Proof.
  intros ops env p tys ms fvs es i ks;revert i;induction ks as[|kind ks ih];intros i hr[|j]t tele hj;try discriminate.
  - destruct kind as[|t0 tele0];[discriminate|];inversion hj;subst t0 tele0;cbn[classFieldsAgree]in hr.
    apply bind_ok in hr as[[doms leaf][hs hr]];apply bind_ok in hr as[[] [hg hr]];apply bind_ok in hr as[[] [hn hr]].
    apply unwrap_ok in hs;apply guard_ok in hg as[hg _];exists doms,leaf;rewrite Nat.add_0_r;auto.
  - destruct kind as[|t0 tele0];cbn[classFieldsAgree]in hr.
    + replace(i+S j)with(S i+j)by lia;exact(ih(S i)hr j t tele hj).
    + apply bind_ok in hr as[[doms leaf][hs hr]];apply bind_ok in hr as[[] [hg hr]];apply bind_ok in hr as[[] [hn hr]].
      replace(i+S j)with(S i+j)by lia;exact(ih(S i)hr j t tele hj).
Qed.
End ClassFieldFacts.
Print Assumptions ClassFieldFacts.targetK53_read.
Print Assumptions ClassFieldFacts.classFieldsAgree_rows.
