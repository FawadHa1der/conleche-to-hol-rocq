(** Detect whether the weak head of a known type is a sort. *)
From Stdlib Require Import Arith.PeanoNat.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence.
From Joint Require Import NestRun Subject PointSort StratChain StratEndpoints SepCancel.
Set Implicit Arguments.
Unset Strict Implicit.

Theorem type_head_run {U G X u} :
  VCtxWF venv_empty U G -> VHasType venv_empty U G X (VSort u) ->
  exists k, forall n, k <= n -> exists y, headRun n X = Some y.
Proof.
  intros wg ty. destruct (type_whnf wg ty) as [y [steps wh]].
  destruct (headRun_complete steps wh) as [k ok].
  exists k. intros n h. exists y. now apply ok.
Qed.

Definition SortWitness U G x y :=
  match y with
  | VSort u => VHasType venv_empty U G x (VSort u)
  | _ => ~ VIsType venv_empty U G x
  end.

Lemma type_head_witness_raw {U G x T n y} :
  VCtxWF venv_empty U G -> VHasType venv_empty U G x T ->
  headRun n T = Some y -> SortWitness U G x y.
Proof.
  intros wg ty h. destruct (@headRun_sound U G n T y h) as [steps wh].
  assert (s : VIsType venv_empty U G x -> exists l, y = VSort l).
  { intros [u tx]. destruct (strat_unique VEnvWF_empty strat_empty_sorts
                               empty_sorted_pi wg ty tx) as [v k].
    destruct (subject_sort wg (ex_intro _ _ k)) as [l [st _]].
    exists l. exact (VWHRedS_empty_determ steps wh st ltac:(apply VWHNF_sort)). }
  destruct (VIsDefEq_isType VEnvWF_empty wg ty) as [u ht].
  pose proof (VDF_defeqDF (subject_wh_star empty_sorted_pi wg steps ht) ty) as t.
  destruct y; [|exact t| | | |]; intros k; destruct (s k) as [lev e]; discriminate.
Qed.

Lemma type_head_witness {U G x T n y} :
  DefEqInjectivity venv_empty -> VCtxWF venv_empty U G ->
  VHasType venv_empty U G x T -> headRun n T = Some y -> SortWitness U G x y.
Proof. intros _. exact (@type_head_witness_raw U G x T n y). Qed.

Definition checkSortHead (n : nat) (T : VExpr) : option (option VLevel) :=
  match headRun n T with
  | None => None
  | Some (VSort u) => Some (Some u)
  | Some _ => Some None
  end.

Theorem checkSortHead_complete_raw {U G x T} :
  VCtxWF venv_empty U G -> VHasType venv_empty U G x T ->
  exists o k, (match o with
    | Some u => VHasType venv_empty U G x (VSort u)
    | None => ~ VIsType venv_empty U G x
    end) /\ forall n, k <= n -> checkSortHead n T = Some o.
Proof.
  intros wg tx. destruct (VIsDefEq_isType VEnvWF_empty wg tx) as [u ty].
  destruct (type_whnf wg ty) as [y [steps wh]].
  destruct (headRun_complete steps wh) as [k ok].
  pose proof (type_head_witness_raw wg tx (ok k (Nat.le_refl _))) as h.
  exists (match y with VSort l => Some l | _ => None end), k.
  split; [destruct y; exact h|]. intros n le.
  unfold checkSortHead. rewrite (ok n le). now destruct y.
Qed.

Theorem checkSortHead_complete {U G x T} :
  DefEqInjectivity venv_empty ->
  VCtxWF venv_empty U G -> VHasType venv_empty U G x T ->
  exists o k, (match o with
    | Some u => VHasType venv_empty U G x (VSort u)
    | None => ~ VIsType venv_empty U G x
    end) /\ forall n, k <= n -> checkSortHead n T = Some o.
Proof. intros _. exact (@checkSortHead_complete_raw U G x T). Qed.

Print Assumptions type_head_run.
Print Assumptions type_head_witness_raw.
Print Assumptions checkSortHead_complete_raw.
