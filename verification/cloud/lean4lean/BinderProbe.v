(** A fixed term shape embeds arbitrary ConLeche universe comparisons in
    LeanPort's public checking-grade inference. The inner binder domain
    comes first in the actual comparison. Only universe annotations vary. *)
From Stdlib Require Import List Bool Arith PeanoNat.
From LeanPort Require Checker Syntax UniverseSoundness WhnfPolicy.
From LeanPort Require Import LevelSat.
From ConLeche Require Import Syntax.
From Joint Require Import UniverseBridge LevelDecision EveryName DecodeCNF.
Import ListNotations.
Unset Implicit Arguments.

Local Lemma same_level x y : LP.level_eqb x y = true -> x = y.
Proof.
  revert y. induction x; destruct y; cbn [LP.level_eqb]; intro h;
    try discriminate; try reflexivity.
  - f_equal. now apply IHx.
  - apply andb_true_iff in h as [h1 h2]. f_equal; auto.
  - apply andb_true_iff in h as [h1 h2]. f_equal; auto.
  - f_equal. now apply LP.name_eqb_eq.
  - f_equal. now apply LP.name_eqb_eq.
Qed.

(** A syntactic shortcut cannot turn a negative result into acceptance. *)
Local Lemma step_sorts r ps g u v b :
  decide u v = LP.Accept b ->
  Checker.defeq_step r (budget u v) [] ps g (LP.ESort (translate u))
    (LP.ESort (translate v)) = LP.Accept b.
Proof.
  intro h. unfold Checker.defeq_step, Checker.core_quick.
  change (Checker.core_alpha_eq (LP.ESort (translate u)) (LP.ESort (translate v)))
    with (LP.level_eqb (translate u) (translate v)).
  unfold decide in h. rewrite h.
  destruct (LP.level_eqb (translate u) (translate v)) eqn:he; [|reflexivity].
  apply same_level in he.
  assert (ht : decide u v = LP.Accept true).
  { unfold decide. apply (proj2 (exact_equality _ _ _ (meta_free u) (meta_free v)
        (Nat.le_refl _))). intro rho. now rewrite he. }
  unfold decide in ht. rewrite h in ht. inversion ht. reflexivity.
Qed.

Fixpoint params_of (u : Level) : list LP.name :=
  match u with
  | LZero => []
  | LSucc a => params_of a
  | LMax a b | LIMax a b => params_of a ++ params_of b
  | LParam n => [encode n]
  end.

Local Lemma params_suffice u ps : incl (params_of u) ps ->
  Checker.check_level ps (translate u) = LP.Accept tt.
Proof.
  unfold Checker.check_level. rewrite meta_free.
  assert (h : incl (params_of u) ps -> LP.level_wf ps (translate u) = true).
  { induction u; cbn [params_of translate LP.level_wf]; intro hi.
    - reflexivity.
    - now apply IHu.
    - apply andb_true_iff. split; [apply IHu1|apply IHu2];
        intros x hx; apply hi; apply in_or_app; auto.
    - apply andb_true_iff. split; [apply IHu1|apply IHu2];
        intros x hx; apply hi; apply in_or_app; auto.
    - unfold LP.name_mem. apply existsb_exists. exists (encode n).
      split; [apply hi; left; reflexivity|apply LP.name_eqb_refl]. }
  intro hi. rewrite (h hi). reflexivity.
Qed.

Local Definition name_dec (x y : LP.name) : {x = y} + {x <> y}.
Proof.
  destruct (LP.name_eqb x y) eqn:e.
  - left. now apply LP.name_eqb_eq.
  - right. intro h. subst y. now rewrite LP.name_eqb_refl in e.
Defined.

Definition probe_params u v := nodup name_dec (params_of u ++ params_of v).
Theorem probe_params_unique u v : NoDup (probe_params u v).
Proof. apply NoDup_nodup. Qed.

Definition binder_probe u v :=
  LP.ELam LP.NameAnon LP.BDefault (LP.ESort (translate v))
    (LP.EApp (LP.ELam LP.NameAnon LP.BDefault (LP.ESort (translate u)) (LP.EBVar 0))
      (LP.EBVar 0)).
Definition binder_type u v :=
  LP.EPi LP.NameAnon LP.BDefault (LP.ESort (translate v)) (LP.ESort (translate u)).
Definition infer_probe u v :=
  Checker.infer (S (S (budget u v))) [] (probe_params u v) LP.empty_context (binder_probe u v).

Local Lemma whnf_succ fuel ps g x :
  Checker.check_level ps x = LP.Accept tt ->
  Checker.whnf_method (Checker.checker (S fuel) [] ps) g (LP.ESort (LP.LSucc x))
    = LP.Accept (LP.ESort (LP.LSucc x)).
Proof.
  intro hx. set (r := Checker.checker fuel [] ps).
  set (e := LP.ESort (LP.LSucc x)).
  assert (step : Checker.whnf_round_step r fuel [] ps g e =
                 LP.Accept (WhnfPolicy.WhnfDone e)).
  { unfold Checker.whnf_round_step, e. cbn [Checker.whnf_core_step].
    assert (hs : Checker.check_level ps (LP.LSucc x) = LP.Accept tt) by exact hx.
    rewrite hs. reflexivity. }
  change (WhnfPolicy.run_whnf_rounds (S (Nat.pred WhnfPolicy.normal_whnf_rounds))
    (Checker.whnf_round_step r fuel [] ps g) e = LP.Accept e).
  cbn [WhnfPolicy.run_whnf_rounds]. rewrite step. reflexivity.
Qed.

Theorem infer_decision u v b :
  decide u v = LP.Accept b ->
  infer_probe u v = if b then LP.Accept (binder_type u v) else LP.Reject LP.TypeMismatch.
Proof.
  intro test. set (ps := probe_params u v).
  assert (hu : Checker.check_level ps (translate u) = LP.Accept tt).
  { apply params_suffice. intros x hx. unfold ps, probe_params.
    apply nodup_In. apply in_or_app. now left. }
  assert (hv : Checker.check_level ps (translate v) = LP.Accept tt).
  { apply params_suffice. intros x hx. unfold ps, probe_params.
    apply nodup_In. apply in_or_app. now right. }
  change (Checker.infer_step (Checker.checker (S (budget u v)) [] ps) (S (budget u v))
    [] ps true LP.empty_context (binder_probe u v) =
    if b then LP.Accept (binder_type u v) else LP.Reject LP.TypeMismatch).
  unfold binder_probe. cbn [Checker.infer_step]. rewrite hu, hv.
  cbn [LP.bind].
  rewrite (whnf_succ _ _ _ _ hu), (whnf_succ _ _ _ _ hv).
  change (LP.bind
    (LP.bind (LP.bind (Checker.defeq_step (Checker.checker (budget u v) [] ps)
      (budget u v) [] ps
      (LP.push_binding LP.empty_context (LP.ESort (translate v)) None)
      (LP.ESort (translate u)) (LP.ESort (translate v)))
      (fun ok => LP.require ok LP.TypeMismatch))
      (fun _ => LP.Accept (LP.ESort (translate u))))
    (fun bt => LP.Accept (LP.EPi LP.NameAnon LP.BDefault (LP.ESort (translate v)) bt)) =
    if b then LP.Accept (binder_type u v) else LP.Reject LP.TypeMismatch).
  rewrite (step_sorts _ _ _ _ _ _ test). destruct b; reflexivity.
Qed.

Theorem infer_probe_exact u v :
  infer_probe u v = LP.Accept (binder_type u v) <->
  forall rho, Level_eval rho u = Level_eval rho v.
Proof.
  rewrite <- decision_exact.
  destruct (decision_total u v) as [[|] h]; rewrite (infer_decision _ _ _ h), h;
    split; intro; try reflexivity; discriminate.
Qed.

Theorem cnf_acceptance {n} (phi : CNF n) :
  infer_probe (con (small n)) (con (big phi)) =
    LP.Accept (binder_type (con (small n)) (con (big phi))) <-> ~ Sat phi.
Proof. rewrite infer_probe_exact. apply cnf_semantics. Qed.

Theorem cnf_mismatch {n} (phi : CNF n) :
  infer_probe (con (small n)) (con (big phi)) = LP.Reject LP.TypeMismatch <-> Sat phi.
Proof.
  rewrite <- cnf_negative. unfold cnf_decision.
  destruct (decision_total (con (small n)) (con (big phi))) as [[|] h];
    rewrite (infer_decision _ _ _ h), h; split; intro; try reflexivity; discriminate.
Qed.

Print Assumptions probe_params_unique.
Print Assumptions infer_decision.
Print Assumptions infer_probe_exact.
Print Assumptions cnf_acceptance.
Print Assumptions cnf_mismatch.

From Stdlib Require Import Lia.
(** Exact node and recursion-depth budget counts. These count universe
    trees, assigning unit size to parameter nodes. The number of recursive
    branches and the bit cost of parameter names are separate questions. *)
Local Lemma translated_size x :
  UniverseSoundness.level_nodes (translate (con x)) = vlevel_size x.
Proof.
  induction x; cbn [translate con UniverseSoundness.level_nodes vlevel_size];
    try reflexivity; try rewrite IHx; try rewrite IHx1, IHx2; lia.
Qed.

Theorem cnf_binder_size {n} (phi : CNF n) :
  let u := con (small n) in let v := con (big phi) in
  UniverseSoundness.level_nodes (translate u) +
    UniverseSoundness.level_nodes (translate v) = 20 * n + 2 * cnfSize phi + 6 /\
  S (S (budget u v)) = 10 * n + 2 * cnfSize phi + 7.
Proof.
  cbv zeta. unfold budget. rewrite !translated_size, size_small, size_big. lia.
Qed.

Print Assumptions cnf_binder_size.
