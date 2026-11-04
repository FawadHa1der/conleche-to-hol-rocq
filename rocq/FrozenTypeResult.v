(** Typed full recursor spines preserve membership in their actual motive
    result. This inversion supports the proof-irrelevant output branch. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics SpineModel BlockInstall BlockPositivity
  HoleMono HoleFrame FlatTeleAcc FlatBlockAccess RecursiveHypothesis RecursiveMinor FrozenBlockRecursor FlatRecursorValue CurriedIndexRecursor TupleTower SemanticTelescopeSpine.
Import ListNotations.
Unset Implicit Arguments.
Module FrozenTypeResult.
Section Recursor.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat)(cval':Name->(Name->nat)->V)(env':Env)(ctx:BlockPositivity.NestCtx)(w:nat)(u:nat->nat)
  (ids:nat->list Expr)(data:nat->list FlatBlockAccessibility.CtorDatum)(base:nat->V)(prefix:list Expr)
  (motives:nat->nat).
Theorem member:forall m f values is x,
  length values=length prefix->length is=length(ids m)->
  f ∈ˢ FrozenBlockRecursor.type C M H cval cval' env env' phi ctx w u ids data base prefix motives m->
  SpineModel.Slots f(values++is++[x])->SpineModel.apps f(values++is++[x])<>pt->
  HoleMonotonicity.SpineFit cval' env' phi base prefix values /\
  HoleMonotonicity.SpineFit cval env phi(HoleMonotonicity.consList(firstn(BlockPositivity.ctxNumParams ctx)values)base)(ids m)is /\
  x ∈ˢ P.app C M(FrozenBlockRecursor.carrier C M H cval env phi ctx w u ids data base values m)(TupleTowers.tupW C M(u m)is) /\
  SpineModel.apps f(values++is++[x]) ∈ˢ SpineModel.apps(FrozenBlockRecursor.motives C M motives values m)(is++[x]).
Proof.
  intros m f values is x hv hi hf hs hn.
  destruct(SemanticTelescopeSpine.piArgs_fit C M H cval' env' phi prefix base
    (fun values=>FrozenBlockRecursor.typeAt C M H cval env phi ctx w u ids data base motives values m)
    f values(is++[x])hv hs hn hf)as[hp[hslots hbody]].
  assert(hmid:SpineModel.apps(SpineModel.apps f values)(is++[x])<>pt)by(rewrite <-SpineModel.apps_append;exact hn).
  destruct(SemanticTelescopeSpine.piArgs_fit C M H cval env phi(ids m)(HoleMonotonicity.consList(firstn(BlockPositivity.ctxNumParams ctx)values)base)
    (fun ys=>piV(P.app C M(FrozenBlockRecursor.carrier C M H cval env phi ctx w u ids data base values m)(TupleTowers.tupW C M(u m)ys))
      (fun v=>SpineModel.apps(FrozenBlockRecursor.motives C M motives values m)(ys++[v])))
    (SpineModel.apps f values)is[x]hi hslots hmid hbody)as[hifit[hlast hmajor]].
  assert(hlastne:SpineModel.apps(SpineModel.apps(SpineModel.apps f values)is)[x]<>pt)
    by(rewrite <-SpineModel.apps_append;exact hmid).
  destruct(@SpineModel.slots_typed_cons V ST (SpineModel.apps(SpineModel.apps f values)is)x[]_ _ hlast hlastne hmajor)as[hx[_[hr _]]].
  split;[exact hp|split;[exact hifit|split;[exact hx|]]].
  rewrite (@SpineModel.apps_append V ST values(is++[x])f),
    (@SpineModel.apps_append V ST is[x](SpineModel.apps f values));exact hr.
Qed.
End Recursor.
End FrozenTypeResult.
Print Assumptions FrozenTypeResult.member.
