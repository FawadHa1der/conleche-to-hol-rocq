(** A family with a free local under a growing number of beta
    wrappers at the submitted domain. The body is fixed. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker EagerPolicy Declarations SemanticModel EnvDeclTheory.
From Joint Require Import SingletonBridge PrefixMatch PrefixMatchBridge PrefixMatchAlias
  PrefixMatchStream BodyStream ConvertSweep Expose ExposeChecks AutoGate
  PositiveCompare PositiveInfer PositiveAdmit PositiveBatch PositiveSpine.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition term := lam Universe (lam X X).
Definition sig j := pi Universe (pi (boxes (S j)) (EBVar 1)).
Definition stream j := firstn 1 inputs ++ [decl nF (sig j) term].
Definition result j := extend nF (sig j) term :: env.

Lemma spine_scope j : scoped 1 (boxes j) = true.
Proof.
  induction j;[reflexivity|].
  cbn [boxes scoped]. rewrite IHj. reflexivity.
Qed.

Lemma spine_grade j b n :
  calc b n env [] local (boxes j) = Some Universe.
Proof.
  induction j;[reflexivity|].
  cbn [boxes calc]. rewrite IHj. destruct b,n;reflexivity.
Qed.

Lemma sig_grade j b n : header b n env [] (sig j) = Some (ESort level).
Proof.
  unfold header,sig,pi. cbn [calc].
  fold local. rewrite spine_grade. destruct b,n;reflexivity.
Qed.

Lemma beta j b : meet (S b) env [] poly (sig j) = true.
Proof.
  change (meet b env [] (sweep env [] poly) (sweep env [] (sig j)) = true).
  apply direct. unfold sig,pi. cbn [sweep]. rewrite one_sweep. reflexivity.
Qed.

Lemma travel j k :
  route NormalReduction (S (S k)) env [] empty_context poly (sig j) = certify k j.
Proof.
  destruct k;[reflexivity|].
  change ((certify (S k) j && true) = certify (S k) j). apply andb_true_r.
Qed.

Theorem prepared j b k :
  prepare (S b) k [] (stream j) =
    if j+3 <=? k then Some (result j) else None.
Proof.
  assert (base : one (S b) k [] (decl nU (ESort ExposeChecks.one) (ESort LZero)) =
        Some env) by (destruct k;reflexivity).
  change (match one (S b) k [] (decl nU (ESort ExposeChecks.one) (ESort LZero)) with
      | Some ds => match one (S b) k ds (decl nF (sig j) term) with
        | Some a => Some a | None => None end
      | _ => None end = if j + 3 <=? k then Some (result j) else None).
  rewrite base. unfold one,forecast,ready. cbn [decl].
  assert (scope : scoped 0 (sig j) = true).
  { unfold sig,pi. cbn [scoped]. rewrite spine_scope. reflexivity. }
  rewrite scope,sig_grade. unfold body.
  assert (term_ok : calc (S b) k env [] empty_context term = Some poly)
      by (destruct k;reflexivity).
  rewrite term_ok,beta,travel,measured. destruct (j + 3 <=? k);reflexivity.
Qed.

Lemma sig_scope j : scoped 0 (sig j) = true.
Proof. unfold sig,pi. cbn [scoped]. rewrite spine_scope. reflexivity. Qed.

Lemma sig_supported j : core_supported env (sig j) = true.
Proof.
  assert (q : forall n, core_supported env (boxes n) = true).
  { induction n;[reflexivity|]. cbn [boxes core_supported]. rewrite IHn. reflexivity. }
  unfold sig,pi. cbn [core_supported]. rewrite q. reflexivity.
Qed.

Lemma under_binders k j : k < j + 3 ->
  defeq_method (checker (S (S k)) env []) empty_context poly (sig j) =
  Decline OutOfFuel.
Proof.
  intro lt. pose proof (exact_method k j) as fail.
  destruct (Nat.leb_spec (j+3) k);[lia|].
  assert (inside : defeq_method (checker (S k) env []) local
    (pi X (EBVar 1)) (pi (boxes (S j)) (EBVar 1)) = Decline OutOfFuel).
  { change (defeq_step (checker k env []) k env [] local
      (pi X (EBVar 1)) (pi (boxes (S j)) (EBVar 1)) = Decline OutOfFuel).
    unfold defeq_step,core_quick. cbv zeta.
    assert (mismatch : core_alpha_eq (pi X (EBVar 1)) (pi (boxes (S j)) (EBVar 1))
                       = false) by reflexivity.
    rewrite mismatch. unfold pi. cbn [inference_only defeq_method].
    unfold check_pair in fail. now rewrite fail. }
  change (defeq_step (checker (S k) env []) (S k) env [] empty_context poly (sig j)
    = Decline OutOfFuel).
  unfold defeq_step,core_quick. cbv zeta.
  assert (mismatch : core_alpha_eq poly (sig j) = false) by reflexivity.
  rewrite mismatch. unfold poly,sig,pi. cbn [inference_only defeq_method].
  assert (domain : defeq_method (checker (S k) env []) empty_context Universe Universe
                    = Accept true) by reflexivity.
  rewrite domain. cbn [Syntax.bind]. unfold pi,local,X in inside. now rewrite inside.
Qed.

Lemma fail k j : k < j + 3 ->
  check_declarations (S (S k)) [] (stream j) = Decline OutOfFuel.
Proof.
  intro lt. destruct (view_method (sig_grade j 1 k)) as (t & calc & _ & w & p).
  pose proof (PositiveInfer.fast calc) as i.
  assert (checked : check_header (S (S k)) env nF [] (sig j) = Accept tt).
  { unfold check_header. rewrite sig_scope.
    assert (fr : find_decl nF env = None) by reflexivity. rewrite fr.
    rewrite i. cbn [negb names_unique Syntax.bind]. now rewrite w. }
  assert (sort : sort_of (checker (S (S k)) env []) empty_context (sig j) = Accept level).
  { unfold sort_of. unfold infer in i. rewrite i. cbn [Syntax.bind]. now rewrite p. }
  assert (start : admit (S (S k)) [] (decl nU (ESort ExposeChecks.one) (ESort LZero)) =
    Accept env) by reflexivity.
  assert (typed : infer (S (S k)) env [] empty_context term = Accept poly)
    by (destruct k;reflexivity).
  assert (test : check (S (S k)) env [] empty_context term (sig j) = Decline OutOfFuel).
  { unfold check. rewrite sort,typed. cbn [Syntax.bind]. unfold defeq.
    rewrite sig_supported. assert (q : core_supported env poly = true) by reflexivity.
    rewrite q. cbn [andb]. now rewrite (under_binders lt). }
  unfold stream. cbn [inputs firstn app check_declarations]. rewrite start.
  cbn [Syntax.bind]. unfold decl,admit. rewrite checked. cbn [Syntax.bind].
  now rewrite test.
Qed.

Theorem run j f : check_declarations f [] (stream j) =
  if j+5 <=? f then Accept (result j) else Decline OutOfFuel.
Proof.
  destruct f as [|[|k]].
  - destruct (Nat.leb_spec (j+5) 0);[lia|reflexivity].
  - destruct (Nat.leb_spec (j+5) 1);[lia|].
    unfold stream. cbn [firstn inputs app check_declarations]. unfold decl,admit,check_header. rewrite sig_scope. reflexivity.
  - destruct (Nat.leb_spec (j+5) (S (S k)));[|apply fail;lia].
    assert (ok : prepare 1 k [] (stream j) = Some (result j)).
    { rewrite prepared. destruct (Nat.leb_spec (j+3) k);[reflexivity|lia]. }
    exact (proj1 (from_empty ok)).
Qed.

Theorem optimal j k :
  prepare 1 k [] (stream j) = Some (result j) <->
  check_declarations (S (S k)) [] (stream j) = Accept (result j).
Proof.
  rewrite prepared,run.
  destruct (Nat.leb_spec (j+3) k), (Nat.leb_spec (j+5) (S (S k)));
    try lia;split;congruence.
Qed.

Theorem certified_at j :
  check_declarations (j+5) [] (stream j) = Accept (result j) /\
  chunks (result j) /\ exists tr E, length tr = 2 /\
    certified (result j) tr E /\ rebuild (result j) = Some E /\
    corresponds (result j) E /\ sound E.
Proof.
  assert (ok : prepare 1 (j+3) [] (stream j) = Some (result j)).
  { rewrite prepared,Nat.leb_refl. reflexivity. }
  replace (j+5) with (S (S (j+3))) by lia. exact (from_empty ok).
Qed.

Print Assumptions spine_scope.
Print Assumptions spine_grade.
Print Assumptions sig_grade.
Print Assumptions beta.
Print Assumptions travel.
Print Assumptions prepared.
Print Assumptions sig_scope.
Print Assumptions sig_supported.
Print Assumptions under_binders.
Print Assumptions fail.
Print Assumptions run.
Print Assumptions optimal.
Print Assumptions certified_at.
