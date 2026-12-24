(** Two identity binders with arbitrary, independent closed tree
    annotations. The public checker decides precisely the same shape
    criterion as declarative typing in every injective history. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes SemanticModel
  DeclarativeTyping TypingLemmas PatternConfluence InjectivityPreservation EnvDeclTheory.
From Joint Require Import Arrows ArrowReader ArrowControl TreeCheck CallReader.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition iden a := emit bottom (ident a).
Definition run a b := emit bottom (app (ident a) (ident b)).
Definition target b := arr b b.
Definition match_type a b := same_shape a (target b).
Definition infer_cost a b := S (cost a (target b)).
Definition check_cost a b :=
  S (Nat.max (cost a (target b)) (Nat.max 2 (depth a))).

Lemma id_supported env a : core_supported env (iden a) = true.
Proof. change (core_supported env (T a) && true = true). now rewrite supported. Qed.
Lemma run_supported env a b : core_supported env (run a b) = true.
Proof.
  change (core_supported env (iden a) && core_supported env (iden b) = true).
  now rewrite !id_supported.
Qed.

Section Machine.
Context (env:environment) (ps:list name) (g:Syntax.context).

Theorem runs a b n :
  whnf n env ps g (run a b) = timed 2 n (iden b).
Proof. destruct n as [|[|n]]; [reflexivity| |]; unfold whnf; rewrite run_supported; reflexivity. Qed.

Lemma step_id a n c :
  infer_step (checker (S n) env ps) (S n) env ps c g (iden a) = Accept (T (target a)).
Proof.
  change (iden a) with (ELam NameAnon BDefault (T a) (EBVar 0)).
  unfold target. rewrite join. cbn [infer_step].
  destruct c.
  - rewrite read_type. cbn [bind]. rewrite sort_head by apply level_ok.
    change (Accept (EPi NameAnon BDefault (T a) (Syntax.lift 1 0 (T a))) =
      Accept (EPi NameAnon BDefault (T a) (T a))). now rewrite closed.
  - change (Accept (EPi NameAnon BDefault (T a) (Syntax.lift 1 0 (T a))) =
      Accept (EPi NameAnon BDefault (T a) (T a))). now rewrite closed.
Qed.

Lemma unchecked_id a n :
  infer_type_method (checker (S n) env ps) g (iden a) = Accept (T (target a)).
Proof.
  unfold target. rewrite join.
  change (Accept (EPi NameAnon BDefault (T a) (Syntax.lift 1 0 (T a))) =
    Accept (EPi NameAnon BDefault (T a) (T a))). now rewrite closed.
Qed.

Lemma checked_id a n : infer n env ps g (iden a) = timed 2 n (T (target a)).
Proof.
  destruct n as [|[|n]]; [reflexivity| | apply step_id].
  change (infer_step (checker 0 env ps) 0 env ps true g
    (ELam NameAnon BDefault (T a) (EBVar 0)) = Decline OutOfFuel).
  cbn [infer_step]. now rewrite read_short.
Qed.

Lemma id_head n a :
  whnf_method (checker (S n) env ps) g (T (target a)) = Accept (T (target a)).
Proof. unfold target. rewrite join. reflexivity. Qed.

Lemma target_pi a : T (target a) = EPi NameAnon BDefault (T a) (T a).
Proof. apply join. Qed.

Lemma unchecked_run a b n :
  infer_type_method (checker (S (S n)) env ps) g (run a b) = Accept (T a).
Proof.
  change (infer_step (checker (S n) env ps) (S n) env ps false g
    (EApp (iden a) (iden b)) = Accept (T a)).
  cbn [infer_step]. rewrite step_id. cbn [bind]. rewrite id_head,target_pi.
  cbn [bind]. unfold instantiate. now rewrite fixed.
Qed.

Definition verdict a b : result expr :=
  if match_type a b then Accept (T a) else Reject TypeMismatch.

Theorem inference a b n :
  infer n env ps g (run a b) =
  if infer_cost a b <=? n then verdict a b else Decline OutOfFuel.
Proof.
  assert (k := cost_pos a (target b)).
  destruct n as [|[|n]]; [reflexivity| |].
  - change (infer 1 env ps g (run a b)) with (infer_step (checker 0 env ps) 0 env ps true g
      (EApp (iden a) (iden b))).
    change (iden a) with (ELam NameAnon BDefault (T a) (EBVar 0)).
    cbn [infer_step]. rewrite read_short.
    unfold infer_cost. destruct (Nat.leb_spec (S (cost a (target b))) 1); [lia|reflexivity].
  - unfold infer.
    change (infer_method (checker (S (S n)) env ps) g (run a b)) with
       (infer_step (checker (S n) env ps) (S n) env ps true g (EApp (iden a) (iden b))).
    cbn [infer_step]. rewrite !step_id. cbn [bind]. rewrite id_head, target_pi.
    cbn [bind]. change (application_type_defeq _ _ _ _ _) with
       (cmp env ps (S n) g (T a) (T (target b))).
    rewrite conversion. unfold timed, infer_cost, verdict, match_type.
    change (S (cost a (target b)) <=? S (S n)) with (cost a (target b) <=? S n).
    destruct (cost a (target b) <=? S n); [|reflexivity].
    destruct (same_shape a (target b)); [|reflexivity].
    change (Accept (subst 0 (iden b) (T a)) = Accept (T a)). now rewrite fixed.
Qed.



Lemma unchecked_short a b :
  infer_type_method (checker 1 env ps) g (run a b) = Decline OutOfFuel.
Proof. reflexivity. Qed.

Lemma sort_tree a n :
  sort_of (inference_only (checker (S (S n)) env ps)) g (T a) =
  Accept (rank a).
Proof.
  unfold sort_of. rewrite unchecked, star, only. cbn [bind].
  rewrite sort_head by apply level_ok. reflexivity.
Qed.

Lemma compared a b n :
  cmp env ps (S n) g (run a b) (iden b) =
  (irrelevant <- core_proof_irrel (inference_only (checker n env ps)) n g (run a b) (iden b) ;;
    match irrelevant with
    | Some ok => Accept ok
    | None =>
      let rec := inference_only (checker n env ps) in
      tn <- whnf_core_method rec true g (run a b) ;;
      sn <- whnf_core_method rec true g (iden b) ;;
      progress <- core_lazy_delta (S n) rec n env ps g tn sn ;;
      match progress with
      | ConversionDone ok => Accept ok
      | ConversionStuck t s => core_finish_conversion rec n env ps g t s
      end
    end).
Proof. reflexivity. Qed.

Theorem raw a b n : defeq n env ps g (run a b) (iden b) =
  timed (check_cost a b) n (match_type a b).
Proof.
  destruct n; [reflexivity|].
  unfold defeq. rewrite run_supported, id_supported.
  change (defeq_method (checker (S n) env ps) g) with (cmp env ps (S n) g).
  cbn [andb]. rewrite compared.
  unfold core_proof_irrel. rewrite unchecked.
  unfold check_cost. destruct n as [|[|n]].
  - unfold timed. destruct (Nat.leb_spec (S (Nat.max (cost a (target b)) (Nat.max 2 (depth a)))) 1);
      [lia|reflexivity].
  - rewrite unchecked_short. cbn [bind].
    unfold timed. destruct (Nat.leb_spec (S (Nat.max (cost a (target b)) (Nat.max 2 (depth a)))) 2);
      [lia|reflexivity].
  - rewrite unchecked_run, unchecked_id. cbn [bind]. rewrite sort_tree.
    cbn [bind]. rewrite proof_level.
    change (defeq_method (inference_only (checker (S (S n)) env ps)) g)
      with (cmp env ps (S (S n)) g).
    rewrite conversion.
    unfold timed, match_type.
    repeat match goal with |- context [?x <=? ?y] => destruct (Nat.leb_spec x y) end;
      try reflexivity; try lia.
Qed.

Theorem type_comparison a b n :
  defeq n env ps g (T a) (T b) = timed (cost a b) n (same_shape a b).
Proof.
  destruct n; unfold defeq.
  - assert (h := cost_pos a b). unfold timed. destruct (Nat.leb_spec (cost a b) 0); [lia|reflexivity].
  - rewrite !supported. apply conversion.
Qed.

Definition outcome a b :=
  if match_type a b then Accept tt else Reject TypeMismatch.
Definition decision_cost a b :=
  if match_type a b then check_cost a b else infer_cost a b.

Theorem checked a b n :
  check_defeq n env ps g (run a b) (iden b) =
    if decision_cost a b <=? n then outcome a b else Decline OutOfFuel.
Proof.
  unfold check_defeq. rewrite inference, checked_id.
  unfold verdict,decision_cost,outcome,check_cost,infer_cost.
  destruct (match_type a b) eqn:m; [|destruct (S (cost a (target b)) <=? n); reflexivity].
  pose proof (cost_pos a (target b)).
  destruct (Nat.leb_spec (S (cost a (target b))) n).
  - unfold timed at 1. rewrite (proj2 (Nat.leb_le 2 n) ltac:(lia)). cbn [bind].
    rewrite type_comparison, raw. unfold timed, check_cost.
    rewrite (proj2 (Nat.leb_le (cost a (target b)) n) ltac:(lia)).
    unfold match_type in *. rewrite m.
    destruct (S (Nat.max (cost a (target b)) (Nat.max 2 (depth a))) <=? n); reflexivity.
  - destruct (Nat.leb_spec (S (Nat.max (cost a (target b)) (Nat.max 2 (depth a)))) n);
      [lia|reflexivity].
Qed.
End Machine.


Section Agreement.
Context (env:environment) (ps:list name) (g:Syntax.context).
Context {E:VEnv} {U:nat} {G:list VExpr}
 (wf:VEnvWF E) (inj:DefEqInjectivity E) (valid:VCtxWF E U G).

Lemma type_iff a b : match_type a b = true <->
  VExprWF E U G (VApp (fn a) (fn b)).
Proof. symmetry. exact (decide_application a b wf inj valid). Qed.

Theorem equality_iff a b : match_type a b = true <->
  VIsDefEq E U G (VApp (fn a) (fn b)) (fn b) (A a).
Proof.
  split.
  - intro m. unfold match_type in m. apply shape_exact in m.
    unfold fn. rewrite m. exact (retag_checked U G b wf).
  - intro h. apply type_iff. eexists. exact (VIsDefEq_refl_l h).
Qed.

Theorem infer_iff a b n :
  infer n env ps g (run a b) = Accept (T a) <->
  infer_cost a b <= n /\ VExprWF E U G (VApp (fn a) (fn b)).
Proof.
  rewrite inference, <- type_iff. unfold verdict.
  destruct (Nat.leb_spec (infer_cost a b) n), (match_type a b); intuition (try lia;congruence).
Qed.

Theorem check_iff a b n :
  check_defeq n env ps g (run a b) (iden b) = Accept tt <->
  check_cost a b <= n /\ VIsDefEq E U G (VApp (fn a) (fn b)) (fn b) (A a).
Proof.
  rewrite checked, <- equality_iff. unfold outcome, decision_cost.
  destruct (match_type a b); [destruct (Nat.leb_spec (check_cost a b) n)|
    destruct (Nat.leb_spec (infer_cost a b) n)]; intuition (try lia;congruence).
Qed.

Theorem agreement a b n :
  check_defeq n env ps g (run a b) (iden b) = Accept tt <->
  exists x y t,
    read ps (length G) (run a b) = Some x /\
    read ps (length G) (iden b) = Some y /\
    read ps (length G) (T a) = Some t /\
    infer n env ps g (run a b) = Accept (T a) /\
    whnf n env ps g (run a b) = Accept (iden b) /\
    defeq n env ps g (run a b) (iden b) = Accept true /\
    VIsDefEq E U G x y t.
Proof.
  assert (rd : reads ps (length G) bottom B) by (intro; reflexivity).
  assert (h : read ps (length G) (run a b) = Some (VApp (fn a) (fn b))).
  { apply (emit_read (t:=app (ident a) (ident b)) rd). cbn [Arrows.scoped ident]. lia. }
  assert (e : read ps (length G) (iden b) = Some (fn b)).
  { apply (emit_read (t:=ident b) rd). cbn [Arrows.scoped ident]. lia. }
  assert (s : read ps (length G) (T a) = Some (A a)) by exact (etch_read a rd).
  rewrite check_iff.
  split.
  - intros [bound eq]. exists (VApp (fn a) (fn b)),(fn b),(A a).
    rewrite h,e,s, raw, runs, infer_iff.
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    unfold check_cost in bound. split.
    + split; [unfold infer_cost;lia|eexists; exact (VIsDefEq_refl_l eq)].
    + split; [unfold timed; rewrite (proj2 (Nat.leb_le 2 n) ltac:(lia));reflexivity|].
      split; [|exact eq]. unfold timed, check_cost. rewrite (proj2 (Nat.leb_le _ _) bound).
      now rewrite (proj2 (equality_iff a b) eq).
  - intros (x & y & t & h1 & h2 & h3 & _ & _ & ok & eq).
    rewrite h in h1. rewrite e in h2. rewrite s in h3. rewrite raw in ok.
    injection h1 as <-. injection h2 as <-. injection h3 as <-. split; [|assumption].
    unfold timed in ok. destruct (Nat.leb_spec (check_cost a b) n); congruence.
Qed.
End Agreement.

Print Assumptions iden.
Print Assumptions run.
Print Assumptions target.
Print Assumptions match_type.
Print Assumptions infer_cost.
Print Assumptions check_cost.
Print Assumptions id_supported.
Print Assumptions run_supported.
Print Assumptions runs.
Print Assumptions step_id.
Print Assumptions unchecked_id.
Print Assumptions checked_id.
Print Assumptions id_head.
Print Assumptions target_pi.
Print Assumptions unchecked_run.
Print Assumptions verdict.
Print Assumptions inference.
Print Assumptions unchecked_short.
Print Assumptions sort_tree.
Print Assumptions compared.
Print Assumptions raw.
Print Assumptions type_comparison.
Print Assumptions outcome.
Print Assumptions decision_cost.
Print Assumptions checked.
Print Assumptions type_iff.
Print Assumptions equality_iff.
Print Assumptions infer_iff.
Print Assumptions check_iff.
Print Assumptions agreement.
