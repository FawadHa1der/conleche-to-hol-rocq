(** Products can share an imax level even when neither pair of
    components has the same universe. Check the inferred levels of the
    domains first. The second comparison runs in the first telescope
    only after a successful domain comparison. *)
From Joint Require Import StratDecSpec StratDecLevel StratUnique StratChain
  EquationsInfer Injectivity EmptyKernel StrengthDecIntro.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation E := venv_empty.
Local Abbreviation cl := (VEnvWF_closed VEnvWF_empty).

Definition same_sort n G x y :=
  match inferSort n G x, inferSort n G y with
  | Some u, Some v => Some (strat_levelb u v)
  | _, _ => None
  end.

Lemma same_sort_mono {n m G x y b} :
  same_sort n G x y = Some b -> n <= m -> same_sort m G x y = Some b.
Proof.
  unfold same_sort. intros h le.
  destruct (inferSort n G x) as [u|] eqn:hx; [|discriminate].
  destruct (inferSort n G y) as [v|] eqn:hy; [|discriminate].
  now rewrite (inferSort_mono hx le), (inferSort_mono hy le).
Qed.

Lemma same_sort_settles {U G x y u v} :
  VCtxWF E U G ->
  VHasType E U G x (VSort u) -> VHasType E U G y (VSort v) ->
  Settles (fun n => same_sort n G x y) (vlevel_equiv u v).
Proof.
  intros wg tx ty.
  destruct (inferSort_complete empty_injectivity wg tx) as [a [i [eu hi]]].
  destruct (inferSort_complete empty_injectivity wg ty) as [b [j [ev hj]]].
  exists (strat_levelb a b), (i+j). split.
  - intros n le. unfold same_sort. now rewrite (hi n ltac:(lia)), (hj n ltac:(lia)).
  - rewrite strat_levelb_iff. split; intros h ls.
    + rewrite <- (eu ls), <- (ev ls). exact (h ls).
    + rewrite (eu ls), (ev ls). exact (h ls).
Qed.

Theorem settle_types {c k U G x y u v d e} :
  Success c k -> d+e < k ->
  VCtxWF E U G ->
  VHasType E U G x (VSort u) -> VHasType E U G y (VSort v) ->
  Bound U G x d -> Bound U G y e ->
  Settles (fun n => optAnd (same_sort n G x y) (c n G x y)) (VIsDefEqU E U G x y).
Proof.
  intros ih le wg tx ty bx by_.
  assert (step : vlevel_equiv u v ->
      Settles (fun n => c n G x y) (VIsDefEqU E U G x y)).
  { intro lev. pose proof (@VDF_sortDF E U G v u (VIsDefEq_sort_r VEnvWF_empty wg ty)
      (VIsDefEq_sort_r VEnvWF_empty wg tx) (vlevel_equiv_symm lev)) as align.
    exact (@ih U G x y (VSort u) d e le wg tx (VDF_defeqDF align ty) bx by_). }
  apply (settles_iff (settles_and (same_sort_settles wg tx ty) step)).
  split; [tauto|]. intro eq. split; [|exact eq].
  exact (strat_empty_sort_unique wg (VIsDefEq_refl_r (empty_align wg tx eq)) ty).
Qed.

Theorem settle_pi {c k U G A B C D T i j} :
  Success c k -> 2*S i + 2*S j <= k ->
  VCtxWF E U G -> VHasType E U G (VForallE A B) T ->
  VHasType E U G (VForallE C D) T ->
  Norm U G A i -> Norm U (A :: G) B i -> Norm U G C j -> Norm U (C :: G) D j ->
  Settles (fun n => optAnd
    (optAnd (same_sort n G A C) (c n G A C))
    (optAnd (same_sort n (A :: G) B D) (c n (A :: G) B D)))
    (VIsDefEqU E U G (VForallE A B) (VForallE C D)).
Proof.
  intros ih le wg tx ty na nb nc nd.
  destruct (VHasType_forallE_inv VEnvWF_empty tx) as [[a ta] [b tb]].
  destruct (VHasType_forallE_inv VEnvWF_empty ty) as [[c' tc] [d td]].
  assert (lt : 2*i + 2*j < k) by lia.
  assert (body : VIsDefEqU E U G A C ->
    Settles (fun n => optAnd (same_sort n (A :: G) B D) (c n (A :: G) B D))
      (VIsDefEqU E U (A :: G) B D)).
  { intro ac. pose proof (VDF_symm (empty_align wg ta ac)) as ca.
    exact (settle_types ih lt (strat_cons wg ta) tb (VHasType_defeq_l cl ca td)
      (b_norm nb) (b_norm (norm_cast ca nd))). }
  exact (settles_iff (settles_and
    (settle_types ih lt wg ta tc (b_norm na) (b_norm nc)) body)
    (@compare_pi_iff U G A B C D wg (ex_intro _ a ta) (ex_intro _ b tb))).
Qed.

Print Assumptions same_sort_mono.
Print Assumptions same_sort_settles.
Print Assumptions settle_types.
Print Assumptions settle_pi.
