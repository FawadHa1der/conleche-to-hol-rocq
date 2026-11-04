(** The actual cached six-slot record and stored-definition unfolding body.
    No theorem or opaque declaration unfolds. Universe arity is checked
    before the stored-value cache is queried, in the source order. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall SourceIndex CoreReduction CachedState CachedStored
  CachedInvariant CachedStoredEffects CachedPrimitiveSyntax.
Unset Implicit Arguments.
Module CachedCoreCalls.
Import BlockInstallation CachedState CachedInvariant.
Record CoreFnsI:=mkCoreFnsI{
  whnfCore:bool->nat->Expr->CheckCM Expr;
  whnf:nat->Expr->CheckCM Expr;
  infer:nat->Expr->CheckCM Expr;
  defeq:nat->Expr->Expr->CheckCM bool;
  defeqE:nat->Expr->Expr->CheckCM bool;
  inferIO:nat->Expr->CheckCM Expr
}.
Definition ioView r:=mkCoreFnsI(whnfCore r)(whnf r)(inferIO r)(defeq r)(defeqE r)(inferIO r).
Definition unfoldDefinitionI fe e:CheckCM(option Expr):=
  match getAppFn e with
  |EConst n us=>match SourceIndex.find fe n with
    |Some(CIDefn cv _ _)=>if Nat.eqb(length us)(length(cv_lparams cv))then
      bindC(CachedStored.constValAtM fe n us)(fun value=>
        bindC(CachedPrimitiveSyntax.mkAppNM value(getAppArgs e))(fun result=>retC(Some result)))
      else retC None
    |_=>retC None end
  |_=>retC None end.
Theorem unfolding:forall mode env fe,(forall n,SourceIndex.find fe n=Env_find env n) ->
  forall s e,CSOK mode env s ->exists out,
    unfoldDefinitionI fe e s=ret(CoreReduction.unfoldDefinition env e,out) /\CSOK mode env out.
Proof.
  intros mode env fe lookup s e hs;unfold unfoldDefinitionI,CoreReduction.unfoldDefinition.
  destruct(getAppFn e);try(exists s;split;[reflexivity|exact hs]).
  rewrite lookup;destruct(Env_find env n)as[ci|]eqn:hfind;
    [|exists s;split;[reflexivity|exact hs]].
  destruct ci;try(exists s;split;[reflexivity|exact hs]).
  destruct(Nat.eqb(length l)(length(cv_lparams val)));
    [|exists s;split;[reflexivity|exact hs]].
  pose proof(CachedStoredEffects.stored_indexed mode env fe lookup s hs)as hidx.
  pose proof(CachedStored.values_correct fe s n l hidx)as hc.
  rewrite(CachedStored.value_ext _ _ lookup(n,l))in hc.
  unfold CachedStored.valueAt in hc;rewrite hfind in hc.
  destruct(CachedStored.constValAtM fe n l s)as[error|[value' out]]eqn:hvalue;[discriminate|].
  inversion hc;subst value';exists out;split.
  - unfold bindC;rewrite hvalue;reflexivity.
  - exact(proj1(CachedStoredEffects.values mode env fe lookup s n l _ out hs hvalue)).
Qed.
Theorem io_inference_slot:forall r d e,infer(ioView r)d e=inferIO r d e.
Proof. reflexivity. Qed.
End CachedCoreCalls.
Print Assumptions CachedCoreCalls.unfolding.
