(** Recover semantic telescope fits from an actually graded application
    spine and its proved generated signature. This is an inversion theorem,
    not an extra runtime check; the non-point case is precisely where the
    graded spine determines argument domains. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics SpineModel BlockInstall BlockPositivity
  HoleMono HoleFrame FlatTeleAcc FlatBlockAccess RecursiveHypothesis RecursiveMinor FrozenBlockRecursor FlatRecursorValue CurriedIndexRecursor TupleTower.
Import ListNotations.
Unset Implicit Arguments.
Module SemanticTelescopeSpine.
Section Inversion.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem piArgs_fit:forall fs rho leaf f xs rest,length xs=length fs->SpineModel.Slots f(xs++rest)->
  SpineModel.apps f(xs++rest)<>pt->f ∈ˢ RecursiveHypothesis.piArgs C M H cval env phi rho fs leaf->
  HoleMonotonicity.SpineFit cval env phi rho fs xs /\ SpineModel.Slots(SpineModel.apps f xs)rest /\
  SpineModel.apps f xs ∈ˢ leaf xs.
Proof.
  induction fs as[|a fs ih];intros rho leaf f[|x xs]rest hl hs hn hf;cbn[length]in hl;try discriminate.
  - split;[exact I|split;assumption].
  - cbn[List.app]in hs,hn;cbn[RecursiveHypothesis.piArgs]in hf.
    destruct(@SpineModel.slots_typed_cons V ST f x(xs++rest)(interp cval env phi rho a)
      (fun v=>RecursiveHypothesis.piArgs C M H cval env phi(push v rho)fs(fun ys=>leaf(v::ys)))hs hn hf)as[hx[ht[hmem hne]]].
    destruct(ih(push x rho)(fun ys=>leaf(x::ys))(app f x)xs rest ltac:(lia)ht hne hmem)as[hfit[hslots hval]].
    split;[split;assumption|split;assumption].
Qed.
End Inversion.
Section Recursor.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat)(cval':Name->(Name->nat)->V)(env':Env)(ctx:BlockPositivity.NestCtx)(w:nat)(u:nat->nat)
  (ids:nat->list Expr)(data:nat->list FlatBlockAccessibility.CtorDatum)(base:nat->V)(prefix:list Expr)
  (motives:nat->nat).
Theorem recursor_fit:forall m f values is x,
  length values=length prefix->length is=length(ids m)->
  f ∈ˢ FrozenBlockRecursor.type C M H cval cval' env env' phi ctx w u ids data base prefix motives m->
  SpineModel.Slots f(values++is++[x])->SpineModel.apps f(values++is++[x])<>pt->
  HoleMonotonicity.SpineFit cval' env' phi base prefix values /\
  HoleMonotonicity.SpineFit cval env phi(HoleMonotonicity.consList(firstn(BlockPositivity.ctxNumParams ctx)values)base)(ids m)is /\
  x ∈ˢ P.app C M(FrozenBlockRecursor.carrier C M H cval env phi ctx w u ids data base values m)(TupleTowers.tupW C M(u m)is).
Proof.
  intros m f values is x hv hi hf hs hn.
  destruct(piArgs_fit C M H cval' env' phi prefix base
    (fun values=>FrozenBlockRecursor.typeAt C M H cval env phi ctx w u ids data base motives values m)
    f values(is++[x])hv hs hn hf)as[hp[hslots hbody]].
  assert(hmid:SpineModel.apps(SpineModel.apps f values)(is++[x])<>pt)by(rewrite <-SpineModel.apps_append;exact hn).
  destruct(piArgs_fit C M H cval env phi(ids m)(HoleMonotonicity.consList(firstn(BlockPositivity.ctxNumParams ctx)values)base)
    (fun ys=>piV(P.app C M(FrozenBlockRecursor.carrier C M H cval env phi ctx w u ids data base values m)(TupleTowers.tupW C M(u m)ys))
      (fun v=>SpineModel.apps(FrozenBlockRecursor.motives C M motives values m)(ys++[v])))
    (SpineModel.apps f values)is[x]hi hslots hmid hbody)as[hifit[hlast hmajor]].
  assert(hlastne:SpineModel.apps(SpineModel.apps(SpineModel.apps f values)is)[x]<>pt)
    by(rewrite <-SpineModel.apps_append;exact hmid).
  destruct(@SpineModel.slots_typed_cons V ST (SpineModel.apps(SpineModel.apps f values)is)x[]_ _ hlast hlastne hmajor)as[hx _].
  split;[exact hp|split;assumption].
Qed.
End Recursor.
End SemanticTelescopeSpine.
Print Assumptions SemanticTelescopeSpine.recursor_fit.
