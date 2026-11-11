(** Exact member, ancestor-frame and named-container leaf read-back.
    Staging earlier fields and the generated call binders leaves every
    member/frame image intact. No whole-major syntax equality is used. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity BlockRecursor NestedPosDeriv NestedFieldLeaf
  CallHoleReadback CallSubstitutionSyntax RestoredTelescopeSyntax ReplacementSpines.
Import ListNotations.
Unset Implicit Arguments.
Module CallLeafReadback.
Import BlockInstallation BlockPositivity BlockRecursors CallSubstitutionSyntax RestoredTelescopeSyntax.
Definition SameHoles ctx prog(image:nat->option Expr):Prop:=
  forall v,v<hiAt ctx(length prog)->image v=nestHoleImg ctx prog v.
Theorem staged:forall ctx prog fvs i tel,
  SameHoles ctx prog(imagesAfter(imagesAfter(nestHoleImg ctx prog)(hiAt ctx(length prog))(firstn i fvs))
    (hiAt ctx(length prog)+i)tel).
Proof. intros ctx prog fvs i tel v bound;apply CallHoleReadback.staged_hole;exact bound. Qed.
Theorem member:forall ctx prog image leaf v ty,SameHoles ctx prog image->
  getAppFn leaf=EFVar v ty->ctxNumParams ctx<=v->v<hiAt ctx 0->
  replaceFVars image leaf=mkAppN(EConst(nth(v-ctxNumParams ctx)(ctxNames ctx)NAnon)(map LParam(ctxLps ctx)))
    (ctxParams ctx++map(replaceFVars image)(getAppArgs leaf)).
Proof.
  intros ctx prog image leaf v ty same head low high.
  rewrite <-(mkAppN_getApp leaf)at 1;rewrite CallHoleReadback.replace_apps,head.
  cbn[replaceFVars];rewrite same by(unfold hiAt in *;lia).
  rewrite(CallHoleReadback.member ctx prog v low high);symmetry;apply ReplacementSpines.mkAppN_append.
Qed.
Theorem frame:forall ctx prog image leaf v ty h,SameHoles ctx prog image->
  getAppFn leaf=EFVar v ty->hiAt ctx 0<=v->v<hiAt ctx(length prog)->
  nth_error(rev prog)(v-hiAt ctx 0)=Some h->
  replaceFVars image leaf=mkAppN(EConst(keyName(holeKey h))(keyLevels(holeKey h)))
    (map(replaceFVars(nestHoleImg ctx(skipn(length prog-(v-hiAt ctx 0))prog)))(keyArgs(holeKey h))++
      map(replaceFVars image)(getAppArgs leaf)).
Proof.
  intros ctx prog image leaf v ty h same head low high selected.
  rewrite <-(mkAppN_getApp leaf)at 1;rewrite CallHoleReadback.replace_apps,head.
  cbn[replaceFVars];rewrite same by exact high.
  replace v with(hiAt ctx 0+(v-hiAt ctx 0))at 1 by lia.
  rewrite(CallHoleReadback.frame ctx prog(v-hiAt ctx 0)h selected);symmetry;apply ReplacementSpines.mkAppN_append.
Qed.
Theorem constant:forall image leaf n us,getAppFn leaf=EConst n us->
  replaceFVars image leaf=mkAppN(EConst n us)(map(replaceFVars image)(getAppArgs leaf)).
Proof.
  intros image leaf n us head;rewrite <-(mkAppN_getApp leaf)at 1;rewrite CallHoleReadback.replace_apps,head;reflexivity.
Qed.
Inductive Origin(ctx:NestCtx)(prog:list NestHole)(leaf:Expr):Name->list Level->list Expr->Prop:=
  |member_origin:forall v ty,getAppFn leaf=EFVar v ty->ctxNumParams ctx<=v->v<hiAt ctx 0->
    Origin ctx prog leaf(nth(v-ctxNumParams ctx)(ctxNames ctx)NAnon)(map LParam(ctxLps ctx))(ctxParams ctx)
  |frame_origin:forall v ty h,getAppFn leaf=EFVar v ty->hiAt ctx 0<=v->v<hiAt ctx(length prog)->
    nth_error(rev prog)(v-hiAt ctx 0)=Some h->
    Origin ctx prog leaf(keyName(holeKey h))(keyLevels(holeKey h))
      (map(replaceFVars(nestHoleImg ctx(skipn(length prog-(v-hiAt ctx 0))prog)))(keyArgs(holeKey h)))
  |container_origin:forall n us,getAppFn leaf=EConst n us->Origin ctx prog leaf n us[].
Theorem named:forall ctx prog image leaf trees,SameHoles ctx prog image->NestedFieldLeaf.Leaf ctx prog leaf trees->
  nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))leaf=true->
  exists n us pre,Origin ctx prog leaf n us pre /\
    replaceFVars image leaf=mkAppN(EConst n us)(pre++map(replaceFVars image)(getAppArgs leaf)).
Proof.
  intros ctx prog image leaf trees same kind occurs.
  destruct kind as[[v[ty[head[low[high rest]]]]]|[[v[ty[h[head[low[high[selected rest]]]]]]]|[[n[us[np[cs[t[head rest]]]]]]|free]]].
  - exists(nth(v-ctxNumParams ctx)(ctxNames ctx)NAnon),(map LParam(ctxLps ctx)),(ctxParams ctx);split.
    + eapply member_origin;eassumption.
    + eapply member;eassumption.
  - exists(keyName(holeKey h)),(keyLevels(holeKey h)),
      (map(replaceFVars(nestHoleImg ctx(skipn(length prog-(v-hiAt ctx 0))prog)))(keyArgs(holeKey h)));split.
    + eapply frame_origin;eassumption.
    + eapply frame;eassumption.
  - exists n,us,[];split;[constructor;exact head|apply constant;exact head].
  - rewrite free in occurs;discriminate.
Qed.
Theorem arguments:forall ctx prog image leaf trees,SameHoles ctx prog image->NestedFieldLeaf.Leaf ctx prog leaf trees->
  nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))leaf=true->
  exists n us pre,Origin ctx prog leaf n us pre /\
  getAppFn(replaceFVars image leaf)=EConst n us /\
  getAppArgs(replaceFVars image leaf)=pre++map(replaceFVars image)(getAppArgs leaf).
Proof.
  intros ctx prog image leaf trees same kind occurs;destruct(named _ _ _ _ _ same kind occurs)as[n[us[pre[source shape]]]].
  exists n,us,pre;split;[exact source|rewrite shape,ReplacementSpines.getAppFn_apps,ReplacementSpines.getAppArgs_apps;split;reflexivity].
Qed.
End CallLeafReadback.
Print Assumptions CallLeafReadback.arguments.
