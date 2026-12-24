(** The alpha shortcut on these concrete products ends after exactly 118
    inner binders (123 if the outer indexed domain is absent). When it
    ends, comparison retries one binder deeper with a fresh alpha budget. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Universes Checker Declarations.
From Joint Require Import Singleton LimitDecl LimitGate PrefixMatchAlias
  BodyChecks BodyConvertedChecks CrossBase BodyCalc ZeroFuel BinderFuel BinderFuelBase.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition node A t := EPi NameAnon BDefault A t.
Definition cost_pair (x y:result bool) :=
  (ok <- x ;; if ok then y else Accept false).

Lemma pi_rule n g A t s :
  cmp (S n) g (node A t) (node A s) =
  if core_alpha_eq (node A t) (node A s)
  then Accept true
  else cost_pair (cmp n g A A) (cmp n (push_binding g A None) t s).
Proof.
  unfold cmp,node. rewrite head_step_eq.
  unfold defeq_step,core_quick.
  destruct (core_alpha_eq _ _); [reflexivity|].
  generalize (checker n env [alpha]). intro rec.
  change (defeq_method (inference_only ?k)) with (defeq_method k).
  destruct (defeq_method rec g A A) as [[|]| |]; try reflexivity.
  destruct (defeq_method rec (push_binding g A None) t s); reflexivity.
Qed.

Lemma pi_short n g A t s : core_alpha_eq A A = true ->
  cmp (S n) g (node A t) (node A s) =
  if core_alpha_eq (node A t) (node A s)
  then Accept true else cmp n (push_binding g A None) t s.
Proof.
  intro h. rewrite pi_rule.
  destruct (core_alpha_eq (node A t) (node A s)); [reflexivity|].
  destruct n; [reflexivity|]. unfold cmp. rewrite defeq_alpha by exact h. reflexivity.
Qed.

Lemma pi_hard n g A t s :
  core_alpha_eq A A = true -> expr_eqb t s = false ->
  cmp (S n) g (node A t) (node A s) = cmp n (push_binding g A None) t s.
Proof.
  intros a h. rewrite pi_short by exact a.
  unfold core_alpha_eq. destruct (core_alpha 256 _ _) as [[|] rem] eqn:e; [|reflexivity].
  apply core_alpha_sound in e. unfold node in e. cbn [expr_eqb] in e.
  rewrite h,andb_false_r in e. discriminate.
Qed.

Lemma distinct k d j ok : easy d j ok = false ->
  expr_eqb (products k (domain ok)) (products k (wrappers j (alias d))) = false.
Proof.
  intro h. induction k.
  - destruct ok,j,d;try discriminate;reflexivity.
  - cbn [products expr_eqb]. now rewrite IHk,andb_false_r.
Qed.

Lemma descend k d j ok n g : easy d j ok = false ->
  cmp n g (products k (domain ok)) (products k (wrappers j (alias d))) =
    if k + fee d j ok <=? n then Accept ok else Decline OutOfFuel.
Proof.
  intro h. revert n g. induction k as [|k ih]; intros n g.
  - apply hard_compare,h.
  - destruct n; [reflexivity|].
    change (cmp (S n) g (node prop (products k (domain ok)))
      (node prop (products k (wrappers j (alias d)))) = (if k + fee d j ok <=? n then Accept ok else Decline OutOfFuel)).
    rewrite pi_hard; [apply ih|reflexivity|now apply distinct].
Qed.

Theorem hard_total k d j ok n g : easy d j ok = false ->
  cmp n g (inferred k ok) (header d k j ok) =
    if S (k + fee d j ok) <=? n then Accept ok else Decline OutOfFuel.
Proof.
  intro h. destruct n; [reflexivity|].
  change (cmp (S n) g (node (domain ok) (products k (domain ok)))
    (node (domain ok) (products k (wrappers j (alias d)))) = (if k + fee d j ok <=? n then Accept ok else Decline OutOfFuel)).
  rewrite pi_hard; [apply descend,h|destruct ok;reflexivity|now apply distinct].
Qed.

Lemma body_nodes k ok n :
  core_alpha n (products k (domain ok)) (products k (domain ok)) =
    (9 + 2*k <=? n, n - (9 + 2*k)).
Proof.
  revert n. induction k as [|k ih]; intro n.
  - destruct ok; do 9 (destruct n; [reflexivity|]); cbn [Nat.sub Nat.add Nat.mul];rewrite Nat.sub_0_r;reflexivity.
  - replace (9 + 2*S k) with (2 + (9 + 2*k)) by lia.
    destruct n as [|[|n]]; [reflexivity|reflexivity|]. apply ih.
Qed.

Lemma header_nodes k ok n :
  core_alpha n (inferred k ok) (inferred k ok) =
    (19 + 2*k <=? n, n - (19 + 2*k)).
Proof.
  replace (19 + 2*k) with (10 + (9 + 2*k)) by lia.
  destruct ok; do 10 (destruct n; [reflexivity|]);apply body_nodes.
Qed.

Lemma body_alpha k ok :
  core_alpha_eq (products k (domain ok)) (products k (domain ok)) = (k <=? 123).
Proof.
  unfold core_alpha_eq. rewrite body_nodes. cbn [fst].
  destruct (Nat.leb_spec (9+2*k) 256), (Nat.leb_spec k 123);try lia;reflexivity.
Qed.

Lemma header_alpha k ok : core_alpha_eq (inferred k ok) (inferred k ok) = (k <=? 118).
Proof.
  unfold core_alpha_eq. rewrite header_nodes. cbn [fst].
  destruct (Nat.leb_spec (19+2*k) 256), (Nat.leb_spec k 118);try lia;reflexivity.
Qed.

Lemma body_total k ok n g :
  cmp n g (products k (domain ok)) (products k (domain ok)) =
    if S (k - 123) <=? n then Accept true else Decline OutOfFuel.
Proof.
  revert n g. induction k as [|k ih];intros [|n] g;try reflexivity.
  - destruct ok;reflexivity.
  - cbn [products]. fold (node prop (products k (domain ok))).
    rewrite pi_short by reflexivity.
    change (node prop (products k (domain ok))) with (products (S k) (domain ok)).
    rewrite body_alpha,ih.
    destruct (Nat.leb_spec (S k) 123), (Nat.leb_spec (S (k - 123)) n),
      (Nat.leb_spec (S (S k - 123)) (S n)); try lia;reflexivity.
Qed.

Definition reflexive_fee k := if k <=? 118 then 1 else 2 + (k - 123).

Theorem reflexive_total k ok n g :
  cmp n g (inferred k ok) (inferred k ok) =
    if reflexive_fee k <=? n then Accept true else Decline OutOfFuel.
Proof.
  unfold reflexive_fee. destruct n; [destruct (k <=? 118);reflexivity|].
  unfold inferred,ty. fold (node (domain ok) (products k (domain ok))).
  rewrite pi_short by (destruct ok;reflexivity).
  change (node (domain ok) (products k (domain ok))) with (inferred k ok).
  rewrite header_alpha,body_total. destruct (k <=? 118);reflexivity.
Qed.

Print Assumptions pi_rule.
Print Assumptions pi_short.
Print Assumptions pi_hard.
Print Assumptions distinct.
Print Assumptions descend.
Print Assumptions hard_total.
Print Assumptions body_nodes.
Print Assumptions header_nodes.
Print Assumptions body_alpha.
Print Assumptions header_alpha.
Print Assumptions body_total.
Print Assumptions reflexive_total.
