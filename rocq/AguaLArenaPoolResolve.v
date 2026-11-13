(** Exact sliceRes emitted for string/hash readers. Successful execution
    derives the one-tier bound from its real subtraction guard. *)
From Stdlib Require Import ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaPool AguaLArenaPoolAddress.
Import X64Words X64CompilerBin AguaL AguaLArenaPool AguaLArenaPoolAddress.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPoolResolve.
Definition sliceResolve o l t x :=
  Seq (Assign t (Binary BShr (Var o) (Const (W 40))))
    (Seq (Assign x (Binary BAnd (Var o) (Const (W 1099511627775))))
      (Ite (Compare Ult (Binary BSub (Const (W 1099511627776)) (Var x)) (Var l))
        (Stop (Const (W 564))) Skip)).
Definition sliceResolveState s o t x := setLoc (setLoc s t (poolTier (locals s o))) x (poolIndex (locals s o)).
Local Opaque U W.
Theorem slice_resolve_step p k o l t x s : t<>o -> l<>t -> l<>x ->
  step p k (sliceResolve o l t x) s=
    if U (sub (W 1099511627776) (poolIndex (locals s o)))<?U (locals s l)
    then Error (Aborted (W 564)) else Ok (Normal,sliceResolveState s o t x).
Proof.
  intros TO LT LX; unfold sliceResolve,sliceResolveState.
  cbn [step evalE evalC evalCmp bind setLoc locals].
  rewrite (proj2 (Nat.eqb_neq o t) ltac:(congruence)),Nat.eqb_refl,
    (proj2 (Nat.eqb_neq l x) LX),(proj2 (Nat.eqb_neq l t) LT).
  reflexivity.
Qed.
Theorem slice_resolve_success p k o l t x s r final : t<>o -> l<>t -> l<>x ->
  step p k (sliceResolve o l t x) s=Ok (r,final) ->
  r=Normal /\ final=sliceResolveState s o t x /\ U (poolIndex (locals s o))+U (locals s l)<=1099511627776.
Proof.
  intros TO LT LX; rewrite slice_resolve_step by assumption.
  destruct (U (sub (W 1099511627776) (poolIndex (locals s o)))<?U (locals s l)) eqn:Guard; [discriminate|].
  intro Run; injection Run as Signal Output; subst r final; split; [reflexivity|split; [reflexivity|]].
  apply Z.ltb_ge in Guard; rewrite sub_unsigned in Guard.
  assert (Cap:U (W 1099511627776)=1099511627776) by reflexivity.
  rewrite Cap,Z.mod_small in Guard; pose proof (pool_index_bound (locals s o)); unfold wordModulus in *; lia.
Qed.
Print Assumptions slice_resolve_success.
End AguaLArenaPoolResolve.
