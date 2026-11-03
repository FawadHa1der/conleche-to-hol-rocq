(** Exact Eq.rec expression reduction with domains recovered from grading. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge EqModel Syntax Denotes Semantics
  BasisSyntax SpineModel EqIotaValues.
Import ListNotations.
Unset Implicit Arguments.
Module EqIotaReduction.
Module B:=BasisSyntax.
Module E:=EqValues.
Section Reduction.
Context {V : Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variable(env:Env)(m:EnvModel env).
Hypothesis find_eq:Env_find env eqName=Some B.eqRaw.
Hypothesis find_refl:Env_find env eqReflName=Some B.eqReflRaw.
Hypothesis find_rec:Env_find env eqRecName=Some B.eqRecStored.
Hypothesis val_eq:forall psi,em_cval m eqName psi=@E.eqV V C M H(psi uParamName).
Hypothesis val_refl:forall psi,em_cval m eqReflName psi=pt.
Hypothesis val_rec:forall psi,em_cval m eqRecName psi=@E.eqRecV V C M H(psi uParamName)(psi B.u1Name).
Let cv:=em_cval m.
Theorem reduction : forall phi rho u v A a motive r b t,
  let input:=mkAppN(EConst eqRecName[v;u])[A;a;motive;r;b;t]in
  let output:=mkAppN(instL[B.u1Name;uParamName][v;u]EqIotaValues.rhs)[A;a;motive;r]in
  WellDenoted cv env phi rho input ->interp cv env phi rho input<>pt ->
  WellDenoted cv env phi rho output /\interp cv env phi rho input=interp cv env phi rho output.
Proof.
  intros phi rho u v A a motive r b t input output hw hn;unfold input in hw,hn|-*;unfold output.
  destruct(@SpineModel.wellDenoted_spine_inv V ST cv env phi[A;a;motive;r;b;t](EConst eqRecName[v;u])rho hw)
    as[_[hargs hslots]].
  assert(hhead:interp cv env phi rho(EConst eqRecName[v;u])=@E.eqRecV V C M H(Level_eval phi u)(Level_eval phi v)).
  { unfold cv;cbn[interp];rewrite find_rec,val_rec;reflexivity. }
  rewrite hhead in hslots;rewrite SpineModel.interp_apps,hhead in hn;cbn[map]in hslots,hn.
  destruct(@EqIotaValues.domains V C M H(Level_eval phi u)(Level_eval phi v)_ _ _ _ _ _ hslots hn)
    as[hA[ha[hm[hr[hb ht]]]]].
  set(rhs:=instL[B.u1Name;uParamName][v;u]EqIotaValues.rhs).
  assert(hwr:WellDenoted cv env phi rho rhs).
  { unfold rhs;rewrite(@WellDenoted_instL V ST cv(@em_cval_congr V ST env m)).
    exact(@EqIotaValues.rhs_wd V C M H env m find_eq find_refl _ rho). }
  assert(hval:interp cv env phi rho rhs=@EqIotaValues.tower V C M H(Level_eval phi u)(Level_eval phi v)).
  { unfold rhs;rewrite(@interp_instL V ST cv(@em_cval_congr V ST env m)).
    exact(@EqIotaValues.rhs_interp V C M H env m find_eq find_refl val_eq val_refl _ rho). }
  split.
  - apply SpineModel.wellDenoted_spine_of_slots;[exact hwr| |rewrite hval].
    + apply Forall_forall;intros x hx;apply(proj1(Forall_forall _ _)hargs).
      change(In x([A;a;motive;r]++[b;t]));apply in_or_app;left;exact hx.
    + exact(@EqIotaValues.tower_slots V C M H(Level_eval phi u)(Level_eval phi v)_ _ _ _ hA ha hm hr).
  - rewrite !SpineModel.interp_apps,hhead,hval;cbn[map].
    transitivity(interp cv env phi rho r).
    + exact(@E.eqRecV_app V C M H(Level_eval phi u)(Level_eval phi v)_ _ _ _ _ _ hA ha hm hr hb ht).
    + symmetry;exact(@EqIotaValues.tower_app V C M H(Level_eval phi u)(Level_eval phi v)_ _ _ _ hA ha hm hr).
Qed.
End Reduction.
End EqIotaReduction.
Print Assumptions EqIotaReduction.reduction.
