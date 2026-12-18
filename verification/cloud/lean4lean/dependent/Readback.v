(** Reading comparison trees back in a smaller context.
    Weakening maps may skip arbitrary binders. A proof witness, supplied
    only in the large context, is replaced by the common small type,
    which must already live in Prop. Product components require aligning
    two possibly distinct sort labels before descending. *)
From Stdlib Require Import List.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  StrongTyping SubstTheory PatternConfluence.
From Joint Require Import RecoverTyping Subject SubjectRename StratChain
  StratUnique StratEndpoints StratReduction StrengthReduction StrengthClosed
  EmptyKernel SepCancel.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Local Abbreviation E := venv_empty.
Local Abbreviation cl := (VEnvWF_closed VEnvWF_empty).

Definition Rebuild (U : nat) (H : list VExpr) (p q : VExpr) : Prop :=
  forall r G x y T, VCtxLift' r G H -> VCtxWF E U G -> VCtxWF E U H ->
    p = vlift' r x -> q = vlift' r y ->
    VHasType E U G x T -> VHasType E U G y T -> VIsDefEq E U G x y T.

Definition RebuildSpine (U : nat) (H : list VExpr) (p q : VExpr) : Prop :=
  forall r G x y, VCtxLift' r G H -> VCtxWF E U G -> VCtxWF E U H ->
    p = vlift' r x -> q = vlift' r y ->
    VExprWF E U G x -> VExprWF E U G y -> VIsDefEqU E U G x y.

Lemma read_proof {U H x y P} :
  VHasType E U H P (VSort VLZero) ->
  VHasType E U H x P -> VHasType E U H y P -> Rebuild U H x y.
Proof.
  intros hp hx _ r G a b T w wg wh -> -> ta tb.
  assert (big : VHasType E U H (vlift' r T) (VSort VLZero)).
  { destruct (empty_unique wh hx (VIsDefEq_weak' cl w ta)) as [u h].
    exact (VIsDefEq_refl_r (strat_empty_sort_retype wh hp h)). }
  destruct (VIsDefEq_isType VEnvWF_empty wg ta) as [v ty].
  pose proof (VIsDefEq_weak' cl w ty) as lifted.
  pose proof (strat_empty_sort_unique wh lifted big) as zero.
  refine (VDF_proofIrrel _ ta tb).
  exact (VDF_defeqDF (@VDF_sortDF E U G v VLZero
    (VIsDefEq_sort_r VEnvWF_empty wg ty) I zero) ty).
Qed.

Lemma read_shifts {U H x y p q} :
  VWHRedS E U vpat_empty H x p -> VWHRedS E U vpat_empty H y q ->
  Rebuild U H p q -> Rebuild U H x y.
Proof.
  intros xz yz ih r G a b T w wg wh -> -> ta tb.
  destruct (wh_star_unlift' w xz) as [c [pc ac]].
  destruct (wh_star_unlift' w yz) as [d [qd bd]].
  pose proof (subject_wh_star empty_sorted_pi wg ac ta) as l.
  pose proof (subject_wh_star empty_sorted_pi wg bd tb) as h.
  exact (VDF_trans l (VDF_trans
    (@ih _ _ _ _ _ w wg wh pc qd (VIsDefEq_refl_r l) (VIsDefEq_refl_r h))
    (VDF_symm h))).
Qed.

Lemma read_types {U H A B r G p q} :
  VCtxLift' r G H -> VCtxWF E U G -> VCtxWF E U H ->
  VIsType E U G A -> VIsType E U G B ->
  p = vlift' r A -> q = vlift' r B ->
  VIsDefEqU E U H p q -> Rebuild U H p q ->
  SortedEq E U G A B.
Proof.
  intros w wg wh [u ha] [v hb] -> -> eq ih.
  pose proof (empty_align wh (VIsDefEq_weak' cl w ha) eq) as big.
  pose proof (strat_empty_sort_unique wh (VIsDefEq_weak' cl w hb)
    (VIsDefEq_refl_r big)) as same.
  pose proof (VDF_defeqDF (@VDF_sortDF E U G v u
    (VIsDefEq_sort_r VEnvWF_empty wg hb)
    (VIsDefEq_sort_r VEnvWF_empty wg ha) same) hb) as hb'.
  exists u. exact (@ih _ _ _ _ _ w wg wh eq_refl eq_refl ha hb').
Qed.

Lemma read_pi {U H A B C D} :
  VIsDefEqU E U H A C -> VIsDefEqU E U (A :: H) B D ->
  Rebuild U H A C -> Rebuild U (A :: H) B D ->
  Rebuild U H (VForallE A B) (VForallE C D).
Proof.
  intros eq1 eq2 ih jh r G x y T w wg wh l h tx ty.
  destruct x as [| | | | |a b], y as [| | | | |c d];
    cbn [vlift'] in l, h; try discriminate.
  injection l as -> ->. injection h as -> ->.
  destruct (VHasType_forallE_inv VEnvWF_empty tx) as [ha hb].
  destruct (VHasType_forallE_inv VEnvWF_empty ty) as [hc [v hd]].
  destruct (read_types w wg wh ha hc eq_refl eq_refl eq1 ih) as [u dom].
  pose proof (VIsDefEq_defeqDF_l cl (VDF_symm dom) hd) as moved.
  pose proof (strat_cons wg (VIsDefEq_refl_l dom)) as sg.
  pose proof (strat_cons wh (VIsDefEq_weak' cl w (VIsDefEq_refl_l dom))) as sh.
  destruct (read_types (VCtxLift'_cons a w) sg sh hb (ex_intro _ v moved)
    eq_refl eq_refl eq2 jh) as [s fib].
  exact (empty_align wg tx (ex_intro _ _ (VDF_forallEDF dom fib))).
Qed.

Print Assumptions read_proof.
Print Assumptions read_shifts.
Print Assumptions read_types.
Print Assumptions read_pi.
