(** Every index argument of the actual runtime residual reads as the
    corresponding stored return argument under the full certified value
    spine. The equality is before tuple encoding; no injectivity of an
    applied inductive type is used. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockParts BlockInstall BlockPositivity
  OpenTyping FlatPosMono HoleMono ParameterReading ParameterSpines ParameterResultReading
  DeclaredCrestReading ConstructorResidualSyntax IotaExecution.
Import ListNotations.
Unset Implicit Arguments.
Module SourceRuntimeResultIndices.
Import BlockInstallation BlockPositivity OpenTyping FlatPositivityMono ParameterSpines.
Section Indices.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem reading:forall T args fs body residual d name us np,
  (forall a,In a args->Scoped d a)->fvarRange T=0->bvarBound T=0->
  InductiveBlocks.stripPis(length args)T=Some(fs,body)->getAppFn body=EConst name us->
  IotaExecution.piResidual T args=Some residual->forall rho,
  map(fun a=>interp cval env phi rho(readAt d a))(skipn np(getAppArgs residual))=
  map(interp cval env phi(HoleMonotonicity.consList(map(fun a=>interp cval env phi rho(readAt d a))args)rho))
    (skipn np(getAppArgs body)).
Proof.
  intros T args fs body residual d name us np hargs hf hb hs hh hr rho.
  rewrite(ConstructorResidualSyntax.residual T args fs body residual hs hr),
    (ParameterResultReading.substituted_args body name us hh args 0),skipn_map,map_map.
  apply map_ext_in;intros e he.
  assert(hein:In e(getAppArgs body)).
  { rewrite <-(firstn_skipn np(getAppArgs body));apply in_or_app;right;exact he. }
  destruct(ParameterTelescopeReading.stripPis_bounds(length args)T fs body hs 0 0 ltac:(lia)ltac:(lia))as[hbf hbb].
  destruct(ParameterResultReading.args_bounds body 0(length args)hbf ltac:(lia)e hein)as[hef heb].
  pose proof(ParameterResultReading.substituted_result cval env phi args e 0 d hargs ltac:(lia)ltac:(lia)[]rho eq_refl)as hread.
  cbn[HoleMonotonicity.consList Nat.add]in hread;unfold readAt at 1;rewrite hread.
  rewrite DeclaredConstructorReading.closeN_no_free by lia;reflexivity.
Qed.
End Indices.
End SourceRuntimeResultIndices.
Print Assumptions SourceRuntimeResultIndices.reading.
