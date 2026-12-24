(** Surround the entire proposed theorem type by m+1 beta redexes.
    Compare the bidirectional BinderFuel family at the same term and
    with its original j inner wrappers. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes EagerPolicy Declarations.
From Joint Require Import Singleton LimitGate PrefixMatchAlias CrossBase
  BodyChecks BodyConvertedChecks BodyCalc ZeroFuel BinderFuel BinderFuelBase
  BinderFuelPi BinderFuelResult.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition hold t := EApp (ELam NameAnon BDefault prop t) pbody.
Fixpoint delay m t := match m with 0 => t | S a => hold (delay a t) end.
Definition goal m d k j ok := delay (S m) (header d k j ok).
Definition claim m d k j ok :=
  InputTheorem BodyChecks.fresh [alpha] (goal m d k j ok) (term k ok).
Definition output m d k j ok :=
  entry theorem BodyChecks.fresh [alpha] (goal m d k j ok) (term k ok) :: env.

Lemma scope i m d k j ok : scoped i (delay m (header d k j ok)) = true.
Proof.
  revert i. induction m;intro i.
  - assert (p : forall h, scoped h (products k (wrappers j (alias d))) = true).
    { induction k;intro h;[apply wrapper_scope|]. cbn [products scoped]. rewrite IHk. reflexivity. }
    cbn [delay header ty scoped]. rewrite p. destruct ok;reflexivity.
  - cbn [delay hold scoped]. rewrite IHm. reflexivity.
Qed.

Lemma support m d k j ok : core_supported env (delay m (header d k j ok)) = true.
Proof.
  induction m;[apply ty_supported,wrapper_supported|].
  cbn [delay hold core_supported]. rewrite IHm. reflexivity.
Qed.

Lemma idle e : forall i vs, scoped i e = true -> subst_many i vs e = e.
Proof.
  induction e;intros i vs h;cbn [scoped subst_many] in *;try reflexivity.
  - now rewrite h.
  - apply andb_true_iff in h as [a b]. now rewrite IHe1,IHe2.
  - apply andb_true_iff in h as [a p]. now rewrite IHe1,IHe2.
  - apply andb_true_iff in h as [a p]. now rewrite IHe1,IHe2.
  - rewrite !andb_true_iff in h. destruct h as [[a p] q]. now rewrite IHe1,IHe2,IHe3.
  - now rewrite IHe.
  - now rewrite IHe.
Qed.

Lemma peel n g t : scoped 0 t = true ->
  read_head (S n) g (hold t) = read_head n g t.
Proof.
  intro h. destruct n as [|n];[reflexivity|].
  assert (step : read_head (S (S n)) g (hold t) = read_head (S n) g (subst_many 0 [pbody] t))
    by (destruct t;reflexivity). rewrite step.
  now rewrite idle.
Qed.

Lemma expose n g m d k j ok :
  read_head n g (delay m (header d k j ok)) =
  if S m <=? n then Accept (header d k j ok) else Decline OutOfFuel.
Proof.
  revert n. induction m as [|m ih];intros [|n];try reflexivity.
  cbn [delay]. rewrite peel by apply scope. apply ih.
Qed.

Definition see n := infer_type_method (checker (S (S n)) env [alpha]).

Lemma level k : check_level [alpha] (level_of k) = Accept tt.
Proof. apply tower_ok. Qed.

Lemma products_level n k ok g :
  see n g (products k (domain ok)) = Accept (ESort (tower k)).
Proof.
  change (infer_step (checker (S n) env [alpha]) (S n) env [alpha] false
     g (products k (domain ok)) = Accept (ESort (tower k))).
  revert g. induction k as [|k ih];intro g.
  - destruct ok;reflexivity.
  - cbn [products infer_step]. rewrite ih. cbn [Syntax.bind]. rewrite (whnf_sort n env (push_binding g prop None) (tower_ok k)).
    reflexivity.
Qed.

Lemma level_seen n k ok g :
  see n g (inferred k ok) = Accept (ESort (level_of k)).
Proof.
  pose proof (products_level n k ok (push_binding g (domain ok) None)) as h.
  change (infer_step (checker (S n) env [alpha]) (S n) env [alpha] false
    (push_binding g (domain ok) None) (products k (domain ok)) = Accept (ESort (tower k))) in h.
  change (infer_step (checker (S n) env [alpha]) (S n) env [alpha] false
    g (inferred k ok) = Accept (ESort (level_of k))).
  unfold inferred,ty. cbn [infer_step]. rewrite h. cbn [Syntax.bind].
  rewrite (whnf_sort n env (push_binding g (domain ok) None) (tower_ok k)).
  destruct ok;reflexivity.
Qed.

Lemma irrelevant n g k ok s :
  core_proof_irrel (inference_only (checker (S (S n)) env [alpha])) (S (S n))
    g (inferred k ok) s =
  if k <=? n then Accept None else Decline OutOfFuel.
Proof.
  unfold core_proof_irrel. cbn [inference_only infer_method]. fold (see n).
  rewrite level_seen. cbn [Syntax.bind]. unfold sort_of.
  set (rec := inference_only (checker (S (S n)) env [alpha])).
  assert (a : infer_method rec g (ESort (level_of k)) = Accept (ESort (LSucc (level_of k)))).
  { change ((ignored <- check_level [alpha] (level_of k) ;; Accept (ESort (LSucc (level_of k)))) =
      Accept (ESort (LSucc (level_of k)))). now rewrite level. }
  rewrite a. cbn [Syntax.bind].
  unfold rec. cbn [inference_only whnf_method].
  rewrite (@whnf_sort (S n) env [alpha] g (LSucc (level_of k)) (level k)).
  cbn [Syntax.bind]. rewrite ZeroFuel.exact.
  unfold quick,level_of,budget. cbn [level_has_meta cost zero].
  rewrite guard_meta,guard_cost. cbn [Nat.leb]. destruct (k <=? n);reflexivity.
Qed.

Print Assumptions scope.
Print Assumptions support.
Print Assumptions idle.
Print Assumptions peel.
Print Assumptions expose.
Print Assumptions level.
Print Assumptions products_level.
Print Assumptions level_seen.
Print Assumptions irrelevant.
