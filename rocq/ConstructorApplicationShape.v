(** Full constructor application exposes the actual member-local injection
    or one of the two off-domain values. This follows from the definition
    of the curried set function, without equating any parameter lists. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics SpineModel
  BlockPositivity HoleMono HoleFrame FlatBlockAccess FlatBlockValues InductiveValues IndexedCtor CurriedConstructorInstall.
Import ListNotations.
Unset Implicit Arguments.
Module ConstructorApplicationShape.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat)(ctx:BlockPositivity.NestCtx)(w:nat)(u:nat->nat)
  (ids:nat->list Expr)(data:nat->list FlatBlockAccessibility.CtorDatum)(base:nat->V)(pds:list Expr).
Theorem full:forall m j ps xs,
  length ps=length pds->length xs=length(nth j(FlatBlockAccessibility.fields ctx data m)[])->
  SpineModel.apps(CurriedConstructorInstallation.curried C M H cval env phi ctx w u ids data base pds m j)(ps++xs)=
      IndexedConstructors.injection C M w j xs \/
  SpineModel.apps(CurriedConstructorInstallation.curried C M H cval env phi ctx w u ids data base pds m j)(ps++xs)=P.empty C M \/
  SpineModel.apps(CurriedConstructorInstallation.curried C M H cval env phi ctx w u ids data base pds m j)(ps++xs)=P.pt C M.
Proof.
  intros m j ps xs hp hx;rewrite SpineModel.apps_append;unfold CurriedConstructorInstallation.curried.
  destruct(MemberHoleFrames.holeFam_full C M H cval env phi pds base ps
    (fun ys=>CurriedConstructorInstallation.constructorAt C M H cval env phi ctx w u ids data(HoleMonotonicity.consList ys base)m j)hp)
    as[[hfit he]|[hn[he|he]]];unfold ST in he|-*;rewrite he.
  - unfold CurriedConstructorInstallation.constructorAt,AcceptedInductiveValues.constructor,InductiveValues.constructorValue.
    destruct(MemberHoleFrames.holeFam_full C M H cval env phi(nth j(FlatBlockAccessibility.fields ctx data m)[])
      (CurriedConstructorInstallation.frameAt C M H cval env phi ctx w u ids data(HoleMonotonicity.consList ps base))xs
      (fun ys=>IndexedConstructors.injection C M w j ys)hx)as[[hf he']|[hn[he'|he']]];
      unfold ST in he';[left|right;left|right;right];exact he'.
  - right;left;apply(MemberHoleFrames.apps_empty C M H).
  - right;right;exact(@SpineModel.apps_pt V ST xs).
Qed.
End Reading.
End ConstructorApplicationShape.
Print Assumptions ConstructorApplicationShape.full.
