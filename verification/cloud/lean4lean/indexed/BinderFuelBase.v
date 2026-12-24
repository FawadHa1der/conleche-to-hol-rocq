(** Cost of comparing a concrete indexed application with a wrapped
    alias in any context. The right head is exposed independently of
    the lazy delta path. Both subcomputations reuse the same budget. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Universes Checker Declarations.
From Joint Require Import Singleton LimitDecl LimitGate PrefixMatchAlias
  BodyChecks BodyConvertedChecks CrossBase BodyCalc ZeroFuel BinderFuel.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition read_head n g t := whnf_core_method (checker n env [alpha]) true g t.
Definition expose d j := j + (if count d =? 0 then 2 else 1).
Definition charge d (ok:bool) := if ok then Nat.max 2 (count d) else 5.
Definition easy d j ok := ok && (count d =? 0) && (j =? 0).
Definition fee d j ok := S (Nat.max (charge d ok) (expose d j)).

Lemma unbox n g x : read_head (S n) g (wrap x) = read_head n g x.
Proof. destruct n;reflexivity. Qed.

Lemma exposed_head n g d j :
  read_head n g (wrappers j (alias d)) =
    if expose d j <=? n then Accept (alias d) else Decline OutOfFuel.
Proof.
  revert n. induction j as [|j ih]; intro n.
  - destruct d,n as [|[|n]];reflexivity.
  - destruct n; [reflexivity|]. cbn [wrappers]. rewrite unbox. apply ih.
Qed.

Definition last n g x y :=
  let rec := inference_only (checker n env [alpha]) in
  step <- core_lazy_delta (S n) rec n env [alpha] g x y ;;
  match step with
  | ConversionDone b => Accept b
  | ConversionStuck t s => core_finish_conversion rec n env [alpha] g t s
  end.

Lemma final n g d ok :
  last (S (S n)) g (domain ok) (alias d) =
    if charge d ok <=? S (S n) then Accept ok else Decline OutOfFuel.
Proof.
  destruct ok,d,n as [|[|[|n]]];reflexivity.
Qed.

Lemma costly n g d j ok : easy d j ok = false ->
  cmp (S (S (S n))) g (domain ok) (wrappers j (alias d)) =
  (s <- read_head (S (S n)) g (wrappers j (alias d)) ;;
   last (S (S n)) g (domain ok) s).
Proof.
  intro h. set (rec := inference_only (checker (S (S n)) env [alpha])).
  assert (q : core_quick rec (S (S n)) g (domain ok) (wrappers j (alias d)) = Accept None)
    by (destruct d,ok,j;try discriminate;reflexivity).
  assert (t : core_true_shortcut rec env g (domain ok) (wrappers j (alias d)) = Accept false)
    by (destruct ok,j,d;reflexivity).
  assert (p : core_proof_irrel rec (S (S n)) g (domain ok) (wrappers j (alias d)) = Accept None)
    by (destruct ok;reflexivity).
  assert (w : whnf_core_method rec true g (domain ok) = Accept (domain ok))
    by (destruct ok;reflexivity).
  unfold cmp. rewrite head_step_eq. unfold defeq_step. cbv zeta. fold rec.
  rewrite q. cbn [Syntax.bind]. rewrite t. cbn [Syntax.bind].
  rewrite p. cbn [Syntax.bind]. rewrite w. reflexivity.
Qed.

Theorem hard_compare f g d j ok : easy d j ok = false ->
  cmp f g (domain ok) (wrappers j (alias d)) =
    if fee d j ok <=? f then Accept ok else Decline OutOfFuel.
Proof.
  intro h. destruct f as [|[|[|n]]].
  - reflexivity.
  - destruct d,j,ok;try discriminate;reflexivity.
  - assert (lb : 3 <= fee d j ok) by (unfold fee,charge;destruct ok;lia).
    destruct (Nat.leb_spec (fee d j ok) 2); [lia|].
    destruct d,j,ok;try discriminate;reflexivity.
  - rewrite costly by exact h. rewrite exposed_head. unfold fee.
    destruct (Nat.leb_spec (expose d j) (S (S n))); cbn [Syntax.bind].
    + rewrite final.
      destruct (Nat.leb_spec (charge d ok) (S (S n))),
        (Nat.leb_spec (S (Nat.max (charge d ok) (expose d j))) (S (S (S n))));
        try lia;reflexivity.
    + destruct (Nat.leb_spec (S (Nat.max (charge d ok) (expose d j))) (S (S (S n))));
        try lia;reflexivity.
Qed.

Print Assumptions unbox.
Print Assumptions exposed_head.
Print Assumptions final.
Print Assumptions costly.
Print Assumptions hard_compare.
