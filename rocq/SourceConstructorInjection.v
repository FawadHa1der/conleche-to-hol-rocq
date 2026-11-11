(** A saturated actual constructor expression has its retained injection
    whenever its value lies in a positive carrier. The constructor's own
    universe valuation and parameters may differ from the recursor's;
    excluding the two off-domain values is enough for this equation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockPositivity OpenTyping HoleMono FlatBlockAccess CurriedConstructorInstall
  SpineModel SourceSpines SourceProjectionTypes ConstructorInstanceShape IndexedCtor.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructorInjection.
Import OpenTyping.
Section Injection.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat)(ctx:BlockPositivity.NestCtx)
  (w:nat)(u:nat->nat)(ids:nat->list Expr)(data:nat->list FlatBlockAccessibility.CtorDatum)(base:nat->V).
Theorem positive:forall next nextval theta dep rho e name us pds m j np nf target,
  getAppFn e=EConst name us->length(getAppArgs e)=np+nf->length pds=np->
  length(nth j(FlatBlockAccessibility.fields ctx data m)[])=nf->
  SourceProjectionTypes.head nextval next theta name us=
    CurriedConstructorInstallation.curried C M H cval env phi ctx w u ids data base pds m j->
  target<>0->interp nextval next theta rho(readAt dep e)<>P.empty C M->
  interp nextval next theta rho(readAt dep e)<>P.pt C M->
  interp nextval next theta rho(readAt dep e)=IndexedConstructors.injection C M target j
    (skipn np(map(fun a=>interp nextval next theta rho(readAt dep a))(getAppArgs e))).
Proof.
  intros next nextval theta dep rho e name us pds m j np nf target hh hn hp hf hhead ht hem hpt.
  set(values:=map(fun a=>interp nextval next theta rho(readAt dep a))(getAppArgs e)).
  assert(hlen:length values=np+nf)by(unfold values;rewrite length_map;exact hn).
  assert(hread:interp nextval next theta rho(readAt dep e)=
    SpineModel.apps(CurriedConstructorInstallation.curried C M H cval env phi ctx w u ids data base pds m j)values).
  { rewrite <-(mkAppN_getApp e)at 1;rewrite SourceSpines.reading,hh.
    change(readAt dep(EConst name us))with(EConst name us).
    rewrite SpineModel.interp_apps,SourceProjectionTypes.head_rho,hhead,map_map;reflexivity. }
  rewrite hread in hem,hpt|-*.
  rewrite <-(firstn_skipn np values)at 1.
  eapply ConstructorInstanceShape.positive_result.
  - exact ht.
  - rewrite length_firstn,hlen,hp;lia.
  - rewrite length_skipn,hlen,hf;lia.
  - rewrite firstn_skipn;exact hem.
  - rewrite firstn_skipn;exact hpt.
Qed.
End Injection.
End SourceConstructorInjection.
Print Assumptions SourceConstructorInjection.positive.
