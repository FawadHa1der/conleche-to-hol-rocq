(** Persistent value-level rules for the source checker's nonpoint
    reduction contract. Unlike PlainRule.Law, computation is required only
    on a graded application whose result is not the distinguished point.
    The RHS has an unconditional closed reading; arguments are arbitrary
    semantic values, including readings of terms from later declarations. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics SpineModel RecursorTransfer EnvironmentGrowth.
Import ListNotations.
Unset Implicit Arguments.
Module NonpointRule.
Section Rules.
Context{V:Type}{ST:SetTheory V}.
Record Law(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat)
  (rhs:Expr)(rv cv rhsV:V)(mI rP cP cF:nat):Prop:={
  rhs_reading:forall rho,WellDenoted cval env phi rho rhs /\ interp cval env phi rho rhs=rhsV;
  rule_compute:forall xs ys,length xs=mI->length ys=cP+cF->
    SpineModel.Slots rv(xs++[SpineModel.apps cv ys])->
    SpineModel.apps rv(xs++[SpineModel.apps cv ys])<>pt->
    SpineModel.apps rv(xs++[SpineModel.apps cv ys])=
      SpineModel.apps rhsV(firstn rP xs++skipn cP ys) /\
    SpineModel.Slots rhsV(firstn rP xs++skipn cP ys)
}.
Theorem extend:forall cval env phi rhs rv cv rhsV mI rP cP cF ci value,
  Env_find env(ci_name ci)=None->Law cval env phi rhs rv cv rhsV mI rP cP cF->
  Law(extend_cval cval(ci_name ci)value)(mkEnv(ci::env_consts env)(env_tables env))phi rhs rv cv rhsV mI rP cP cF.
Proof.
  intros cval env phi rhs rv cv rhsV mI rP cP cF ci value hf[hr hc];constructor;[|exact hc].
  exact(@RecursorTransfer.closed_reading_extend V ST cval env ci value hf phi rhs rhsV hr).
Qed.
Theorem grows:forall env cval env' cval',EnvironmentGrowth.Grows env cval env' cval'->
  forall phi rhs rv cv rhsV mI rP cP cF,Law cval env phi rhs rv cv rhsV mI rP cP cF->
  Law cval' env' phi rhs rv cv rhsV mI rP cP cF.
Proof. intros env cval env' cval' hg;induction hg;intros;[assumption|eapply extend;eauto]. Qed.
Theorem reduct:forall cval env phi rhs rv cv rhsV mI rP cP cF,
  Law cval env phi rhs rv cv rhsV mI rP cP cF->forall rho xs ys,
  length xs=mI->length ys=cP+cF->
  Forall(WellDenoted cval env phi rho)xs->Forall(WellDenoted cval env phi rho)ys->
  SpineModel.Slots rv(map(interp cval env phi rho)xs++[SpineModel.apps cv(map(interp cval env phi rho)ys)])->
  SpineModel.apps rv(map(interp cval env phi rho)xs++[SpineModel.apps cv(map(interp cval env phi rho)ys)])<>pt->
  WellDenoted cval env phi rho(mkAppN rhs(firstn rP xs++skipn cP ys)) /\
  SpineModel.apps rv(map(interp cval env phi rho)xs++[SpineModel.apps cv(map(interp cval env phi rho)ys)])=
    interp cval env phi rho(mkAppN rhs(firstn rP xs++skipn cP ys)).
Proof.
  intros cval env phi rhs rv cv rhsV mI rP cP cF[hr hc]rho xs ys hx hy hxs hys hs hn.
  destruct(hc(map(interp cval env phi rho)xs)(map(interp cval env phi rho)ys))as[he hslots];
    try rewrite length_map;try assumption.
  destruct(hr rho)as[hwr hvr].
  assert(hargs:Forall(WellDenoted cval env phi rho)(firstn rP xs++skipn cP ys)).
  { apply Forall_app;split;apply Forall_forall;intros x hin.
    - apply(proj1(Forall_forall _ _)hxs x);rewrite <-(firstn_skipn rP xs);apply in_or_app;auto.
    - apply(proj1(Forall_forall _ _)hys x);rewrite <-(firstn_skipn cP ys);apply in_or_app;auto. }
  split.
  - apply SpineModel.wellDenoted_spine_of_slots;[exact hwr|exact hargs|].
    rewrite hvr,map_app,<-firstn_map,<-skipn_map;exact hslots.
  - rewrite SpineModel.interp_apps,hvr,map_app,<-firstn_map,<-skipn_map;exact he.
Qed.
End Rules.
End NonpointRule.
Print Assumptions NonpointRule.grows.
Print Assumptions NonpointRule.reduct.
