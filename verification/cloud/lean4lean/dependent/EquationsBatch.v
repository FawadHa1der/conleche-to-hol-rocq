(** Lower bounds in the original ordinary checker. Its weak-head
    evaluator contracts an entire visible lambda prefix in one call.
    A lower bound for individual beta steps would therefore not suffice.

    Here the logical relation is closed under *batched* beta expansion
    of saturated spines. Saturation permits adding arbitrary arguments
    without changing which lambdas the checker contracts. *)
From LeanPort Require Import Syntax Checker.
From Joint Require Import EquationsDecision EquationsSpeed EquationsTower.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Module Batch.
Fixpoint renderLevel u :=
  match u with
  | VLZero => LZero
  | VLSucc l => LSucc (renderLevel l)
  | VLMax a b => LMax (renderLevel a) (renderLevel b)
  | VLIMax a b => LIMax (renderLevel a) (renderLevel b)
  | VLParam _ => LZero
  end.

(** Used only with zero level parameters and an empty signature. *)
Fixpoint render x :=
  match x with
  | VBVar i => EBVar i
  | VSort u => ESort (renderLevel u)
  | VConst c ls => EConst c (map renderLevel ls)
  | VApp f a => EApp (render f) (render a)
  | VLam A b => ELam NameAnon BDefault (render A) (render b)
  | VForallE A B => EPi NameAnon BDefault (render A) (render B)
  end.

Definition endo X := EPi NameAnon BDefault X (lift 1 0 X).
Definition twice X :=
  ELam NameAnon BDefault (endo X)
    (ELam NameAnon BDefault (lift 1 0 X) (EApp (EBVar 1) (EApp (EBVar 1) (EBVar 0)))).
Definition lam A b := ELam NameAnon BDefault A b.

Definition saturated h args out :=
  args <> [] /\ forall rest, core_beta h (args ++ rest) = core_apps out rest.

Definition Regular {A : Type} (R : expr -> A -> Prop) :=
  forall X b args out a, saturated (lam X b) args out ->
  R out a -> R (core_apps (lam X b) args) a.

Definition EndRel {A : Type} (R : expr -> A -> Prop) f (F : A -> A) :=
  forall x a, R x a -> R (EApp f x) (F a).

Lemma core_apps_app f xs ys :
  core_apps f (xs ++ ys) = core_apps (core_apps f xs) ys.
Proof. apply fold_left_app. Qed.

Lemma regular_end {A} {R : expr -> A -> Prop} : Regular R -> Regular (EndRel R).
Proof.
  intros reg X b args out F [nonempty beta] rep x a rx.
  change (R (core_apps (core_apps (lam X b) args) [x]) (F a)).
  rewrite <- (core_apps_app (lam X b) args [x]).
  apply (reg _ _ _ (EApp out x)).
  - split.
    + destruct args; [contradiction|discriminate].
    + intro rest. rewrite <- app_assoc, beta. reflexivity.
  - exact (rep _ _ rx).
Qed.

Lemma twice_rep {A R X} :
  @Regular A R -> EndRel (EndRel R) (twice X) Tower.compose2.
Proof.
  intros reg f F ff x a rx.
  change (R (core_apps (twice X) [f;x]) (F (F a))).
  apply (reg _ _ _ (EApp f (EApp f x))).
  - split; [discriminate|intros [|y rest]; reflexivity].
  - exact (ff _ _ (ff _ _ rx)).
Qed.

Lemma num_rep k :
  forall (A : Type) (R : expr -> A -> Prop) X, Regular R ->
  EndRel (EndRel R) (EApp (render (Tower.num k)) X) (Tower.times (Tower.tower k)).
Proof.
  induction k as [|k ih]; intros A R X reg f F ff.
  - change (EndRel R (core_apps (render Tower.one) [X; f]) (Tower.times 1 F)).
    apply (@regular_end A R reg _ _ _ f).
    + split; [discriminate|intros [|y rest]; reflexivity].
    + exact ff.
  - change (EndRel R (core_apps (render Tower.power) [render (Tower.num k); X; f])
      (Tower.times (2 ^ Tower.tower k) F)).
    apply (@regular_end A R reg _ _ _ (EApp (EApp
      (EApp (render (Tower.num k)) (endo X)) (twice X)) f)).
    + split; [discriminate|intros [|y rest]; reflexivity].
    + intros x a rx. rewrite <- Tower.compose2_power.
      pose proof (ih (A -> A) (EndRel R) (endo X) (regular_end reg)) as big.
      exact (big _ _ (twice_rep reg) _ _ ff _ _ rx).
Qed.

Definition Hard g e k :=
  forall n, n <= k ->
  whnf_core_method (checker n [] []) true g e = Decline OutOfFuel.

Lemma spine_apps h args rest :
  core_spine (core_apps h args) rest = core_spine h (args ++ rest).
Proof.
  unfold core_apps. revert h rest. induction args as [|a args ih]; intros h rest; [reflexivity|].
  cbn [fold_left]. rewrite ih. reflexivity.
Qed.

Lemma batch_step X b args g n : args <> [] ->
  whnf_core_method (checker (S (S n)) [] []) true g (core_apps (lam X b) args) =
  whnf_core_method (checker (S n) [] []) true g (core_beta (lam X b) args).
Proof.
  intro nonempty.
  assert (app : exists f a, core_apps (lam X b) args = EApp f a).
  { induction args using rev_ind; [contradiction|]. rewrite core_apps_app. eexists; eexists; reflexivity. }
  destruct app as [f [a e]]. pose proof (spine_apps (lam X b) args []) as sp.
  rewrite e, app_nil_r in sp. rewrite e.
  change (whnf_core_step (checker (S n) [] []) (S n) [] [] true g (EApp f a) =
    whnf_core_method (checker (S n) [] []) true g (core_beta (lam X b) args)).
  unfold whnf_core_step. rewrite sp. reflexivity.
Qed.

Lemma app_zero X b args g : args <> [] ->
  whnf_core_method (checker 1 [] []) true g (core_apps (lam X b) args) = Decline OutOfFuel.
Proof.
  intro nonempty. induction args using rev_ind; [contradiction|].
  rewrite core_apps_app.
  change (whnf_core_step (checker 0 [] []) 0 [] [] true g (EApp (core_apps (lam X b) args) x) =
    Decline OutOfFuel).
  unfold whnf_core_step. destruct (core_spine _ _). reflexivity.
Qed.

Lemma hard_regular g : Regular (Hard g).
Proof.
  intros X b args out k [nonempty beta] hard [|[|n]] le; [reflexivity|now apply app_zero|].
  rewrite batch_step by assumption. specialize (beta []). rewrite app_nil_r in beta.
  rewrite beta. apply hard. lia.
Qed.

Lemma hard_id g : EndRel (Hard g) (render Squaring.ident) S.
Proof.
  intros x k hard [|[|n]] le; [reflexivity|reflexivity|].
  change (whnf_core_method (checker (S (S n)) [] []) true g
    (core_apps (lam (render Squaring.ty) (EBVar 0)) [x]) = Decline OutOfFuel).
  rewrite batch_step by discriminate. apply (hard (S n)). lia.
Qed.

Theorem checker_whnf_lower_bound k g n : n <= Tower.tower k ->
  whnf_core_method (checker n [] []) true g (render (Tower.term k)) = Decline OutOfFuel.
Proof.
  pose proof (num_rep k (render Squaring.ty) (@hard_regular g)) as rep.
  specialize (rep _ _ (@hard_id g) (render Squaring.prop) 0
    ltac:(intros [|m] le; [reflexivity|lia])).
  rewrite Tower.times_succ in rep. exact (rep n).
Qed.

Print Assumptions num_rep.
Print Assumptions checker_whnf_lower_bound.
End Batch.
