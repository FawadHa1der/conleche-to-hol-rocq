(** An actual constructor universe instance may have a different
    valuation from the recursor. Positive carrier membership excludes both
    off-domain values and a Prop-squashed constructor, so its retained
    member-local tag and field values are still exactly recoverable. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics SpineModel
  BlockPositivity HoleMono HoleFrame FlatBlockAccess FlatBlockValues InductiveValues IndexedCtor
  CurriedConstructorInstall ConstructorApplicationShape.
Import ListNotations.
Unset Implicit Arguments.
Module ConstructorInstanceShape.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat)(ctx:BlockPositivity.NestCtx)(w:nat)(u:nat->nat)
  (ids:nat->list Expr)(data:nat->list FlatBlockAccessibility.CtorDatum)(base:nat->V)(pds:list Expr).
Theorem positive_result:forall target m j ps xs,target<>0->
  length ps=length pds->length xs=length(nth j(FlatBlockAccessibility.fields ctx data m)[])->
  SpineModel.apps(CurriedConstructorInstallation.curried C M H cval env phi ctx w u ids data base pds m j)(ps++xs)<>P.empty C M->
  SpineModel.apps(CurriedConstructorInstallation.curried C M H cval env phi ctx w u ids data base pds m j)(ps++xs)<>P.pt C M->
  SpineModel.apps(CurriedConstructorInstallation.curried C M H cval env phi ctx w u ids data base pds m j)(ps++xs)=
    IndexedConstructors.injection C M target j xs.
Proof.
  intros target m j ps xs ht hp hx he hpt.
  destruct(ConstructorApplicationShape.full C M H cval env phi ctx w u ids data base pds m j ps xs hp hx)as[hv|[hv|hv]];
    [|contradiction|contradiction].
  destruct w;[exfalso;apply hpt;exact hv|destruct target;[contradiction|exact hv]].
Qed.
End Reading.
End ConstructorInstanceShape.
Print Assumptions ConstructorInstanceShape.positive_result.
