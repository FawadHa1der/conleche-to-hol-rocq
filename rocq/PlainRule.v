(** Persistent value-level contracts for unconditional constructor rules.
    The contract is established when a model installs a recursor. Its arguments
    are semantic values, so declarations added later may supply new terms.
    Indexed Prop rules with comparison guards require the separate guarded
    contract; this module does not erase those guards. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics SpineModel RecursorTransfer.
Import ListNotations.
Set Implicit Arguments.
Module PlainRule.
Section Rules.
Context {V : Type} `{ST : SetTheory V}.
Record Law (cval : Name -> (Name -> nat) -> V) (env : Env) (phi : Name -> nat)
    (recTy ctorTy rhs : Expr) (recValue ctorValue rhsValue : V)
    (majorIndex prefix ctorParams ctorFields : nat) : Prop := {
  rec_type_wd : forall rho, WellDenoted cval env phi rho recTy;
  ctor_type_wd : forall rho, WellDenoted cval env phi rho ctorTy;
  rhs_reading : forall rho,
    WellDenoted cval env phi rho rhs /\ interp cval env phi rho rhs = rhsValue;
  rule_compute : forall rho xs ys restR restC,
    length xs = majorIndex -> length ys = ctorParams + ctorFields ->
    SpineModel.TeleFit cval env phi rho recTy
      (xs ++ [SpineModel.apps ctorValue ys]) restR ->
    SpineModel.TeleFit cval env phi rho ctorTy ys restC ->
    SpineModel.apps recValue (xs ++ [SpineModel.apps ctorValue ys]) =
      SpineModel.apps rhsValue (firstn prefix xs ++ skipn ctorParams ys) /\
    SpineModel.Slots rhsValue (firstn prefix xs ++ skipn ctorParams ys)
}.

Theorem law_extend : forall cval env phi recTy ctorTy rhs rv cv rhsV mI rP cP cF
    ci value,
  Env_find env (ci_name ci) = None ->
  Law cval env phi recTy ctorTy rhs rv cv rhsV mI rP cP cF ->
  Law (extend_cval cval (ci_name ci) value)
    (mkEnv (ci :: env_consts env) (env_tables env))
    phi recTy ctorTy rhs rv cv rhsV mI rP cP cF.
Proof.
  intros cval env phi recTy ctorTy rhs rv cv rhsV mI rP cP cF ci value fresh h.
  destruct h as [hr hc hrhs heq]; constructor.
  - intro rho; exact (proj2 (interp_WellDenoted_extend cval env ci value phi recTy rho fresh (hr rho))).
  - intro rho; exact (proj2 (interp_WellDenoted_extend cval env ci value phi ctorTy rho fresh (hc rho))).
  - exact (@RecursorTransfer.closed_reading_extend V ST cval env ci value fresh phi rhs rhsV hrhs).
  - intros rho xs ys restR restC hx hy hfr hfc; apply (heq rho xs ys restR restC hx hy).
    + apply (proj2 (@RecursorTransfer.teleFit_extend_iff V ST cval env ci value fresh
        (xs ++ [SpineModel.apps cv ys]) phi rho recTy restR (hr rho))); exact hfr.
    + apply (proj2 (@RecursorTransfer.teleFit_extend_iff V ST cval env ci value fresh
        ys phi rho ctorTy restC (hc rho))); exact hfc.
Qed.

Theorem reduct_wellDenoted : forall cval env phi recTy ctorTy rhs rv cv rhsV mI rP cP cF,
  Law cval env phi recTy ctorTy rhs rv cv rhsV mI rP cP cF ->
  forall rho xs ys restR restC,
  length xs = mI -> length ys = cP+cF ->
  Forall (WellDenoted cval env phi rho) xs ->
  Forall (WellDenoted cval env phi rho) ys ->
  SpineModel.TeleFit cval env phi rho recTy
    (map (interp cval env phi rho) xs ++ [SpineModel.apps cv (map (interp cval env phi rho) ys)]) restR ->
  SpineModel.TeleFit cval env phi rho ctorTy (map (interp cval env phi rho) ys) restC ->
  WellDenoted cval env phi rho (mkAppN rhs (firstn rP xs ++ skipn cP ys)) /\
  SpineModel.apps rv (map (interp cval env phi rho) xs ++
    [SpineModel.apps cv (map (interp cval env phi rho) ys)]) =
  interp cval env phi rho (mkAppN rhs (firstn rP xs ++ skipn cP ys)).
Proof.
  intros cval env phi recTy ctorTy rhs rv cv rhsV mI rP cP cF h rho xs ys restR restC hx hy hxs hys hfr hfc.
  destruct h as [hr hc hrhs heq].
  destruct (heq rho (map (interp cval env phi rho) xs) (map (interp cval env phi rho) ys)
    restR restC) as [hv hs]; try rewrite length_map; auto.
  destruct (hrhs rho) as [hwr hvr].
  assert (hargs : Forall (WellDenoted cval env phi rho) (firstn rP xs ++ skipn cP ys)).
  { apply Forall_app; split.
    - apply Forall_forall; intros x hin; apply (proj1 (Forall_forall _ _) hxs x).
      assert (hi : In x (firstn rP xs ++ skipn rP xs)) by (apply in_or_app; left; exact hin).
      now rewrite firstn_skipn in hi.
    - apply Forall_forall; intros x hin; apply (proj1 (Forall_forall _ _) hys x).
      assert (hi : In x (firstn cP ys ++ skipn cP ys)) by (apply in_or_app; right; exact hin).
      now rewrite firstn_skipn in hi. }
  split.
  - apply SpineModel.wellDenoted_spine_of_slots; [exact hwr|exact hargs|].
    rewrite hvr,map_app,<- firstn_map,<- skipn_map; exact hs.
  - rewrite SpineModel.interp_apps,hvr,map_app,<- firstn_map,<- skipn_map; exact hv.
Qed.
End Rules.
End PlainRule.
Print Assumptions PlainRule.law_extend.
Print Assumptions PlainRule.reduct_wellDenoted.
