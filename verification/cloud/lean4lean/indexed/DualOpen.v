(** The executable two-constructor indexed block with a Prop-valued
    motive. Read the actual open context and verify both iota calls. *)
From Stdlib Require Import List Arith Bool.
From LeanPort Require Import Syntax Checker Declarations InductiveUtils Inductive
  SemanticModel DeclarativeTyping TypingLemmas PatternConfluence EnvDeclTheory.
From Joint Require Import CallReader LimitDecl LimitTelescope LimitDependent
  LimitRaised LimitProject FibreGate StratChain LimitGate.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition locals :=
  push_binding (push_binding (push_binding empty_context
    (motive LZero) None) atL None) atR None.
Definition arm (b : bool) := if b then 1 else 0.
Definition index b := selector u (arm b).
Definition ctor (b:bool) := EConst (if b then nameL else nameR) [u].
Definition lhs b i := EApp (EApp (EApp (EApp (EApp (EConst nameF [u])
    (EBVar 2)) (EBVar 1)) (EBVar 0)) (index i)) (ctor b).
Definition redex b := lhs b b.
Definition reduct b := EBVar (arm b).
Definition output b := EApp (EApp (EBVar 2) (index b)) (ctor b).

Definition E := env VLZero.
Definition G := ctx VLZero.
Definition Ival (b:bool) := if b then P a else Q a.
Definition Cval (b:bool) := if b then L a else R a.
Definition X b i := LimitTelescope.call (Ival i) (Cval b).
Definition Y b := VBVar (arm b).
Definition Z b i := fibre 2 (Ival i) (Cval b).

Theorem reads b i :
  context [alpha] (bound_context locals) = Some G /\
  read [alpha] (length G) (lhs b i) = Some (X b i) /\
  read [alpha] (length G) (reduct b) = Some (Y b) /\
  read [alpha] (length G) (output b) = Some (Z b b).
Proof. destruct b,i; repeat split; reflexivity. Qed.

Lemma wf_context : VCtxWF E 1 G.
Proof.
  pose proof (base VLZero) as h.
  exact (strat_cons (strat_cons (@strat_cons E 1 [] _ _ I (@tm E VLZero h I))
    (@tleft E VLZero h)) (@tright E VLZero h)).
Qed.

Theorem open_iota b : VIsDefEq E 1 G (X b b) (Y b) (Z b b).
Proof.
  pose proof (@partial E VLZero I eq_refl) as f.
  pose proof (base VLZero) as h. destruct b.
  - exact (@open_rule VLZero I (P a) (L a) 1 (or_introl eq_refl)
      (VHasType_app (VHasType_app f (tp _)) (tl h _)) (@tfirst E VLZero)).
  - exact (@open_rule VLZero I (Q a) (R a) 0 (or_intror (or_introl eq_refl))
      (VHasType_app (VHasType_app f (tq _)) (tr h _)) (@tsecond E VLZero)).
Qed.

(** The evaluator chooses the arm by the major premise, even if the
    index syntactically names the opposite branch. *)
Theorem branch_run tail b i n :
  whnf n (block ++ tail) [alpha] locals (lhs b i) =
    if Nat.leb 3 n then Accept (reduct b) else Decline OutOfFuel.
Proof. destruct n as [|[|[|n]]], b,i; reflexivity. Qed.

Theorem infer_run tail b n :
  let here := infer n (block ++ tail) [alpha] locals in
  here (redex b) = (if Nat.leb 2 n then Accept (output b) else Decline OutOfFuel) /\
  here (reduct b) = (if Nat.leb 1 n then Accept (output b) else Decline OutOfFuel).
Proof. destruct n as [|[|n]], b; split; reflexivity. Qed.

Theorem checked_run tail b n :
  check_defeq n (block ++ tail) [alpha] locals (redex b) (reduct b) =
    if Nat.leb 3 n then Accept tt else Decline OutOfFuel.
Proof. destruct n as [|[|[|n]]], b; reflexivity. Qed.

Theorem mismatch b n :
  let bad := lhs b (negb b) in
  infer n block [alpha] locals bad =
    (if Nat.leb 7 n then Reject TypeMismatch else Decline OutOfFuel) /\
  check_defeq n block [alpha] locals bad (reduct b) =
    (if Nat.leb 7 n then Reject TypeMismatch else Decline OutOfFuel) /\
  defeq n block [alpha] locals bad (reduct b) =
    (if Nat.leb 7 n then Accept false else Decline OutOfFuel).
Proof. destruct n as [|[|[|[|[|[|[|n]]]]]]], b; repeat split; reflexivity. Qed.

(** The gate cannot accept a second recursor regardless of its type. *)
Theorem no_second_rec n p q rest ds : attempt n (p::q::rest) <> Accept ds.
Proof. intro h. destruct (submitted_small h) as (d & k & clash & _). discriminate. Qed.

Theorem admitted_both n recs ds :
  attempt n recs = Accept ds ->
  project ds = Some (decl VLZero) /\
  VEnvDeclsWF [VDInduct (decl VLZero)] E /\ DefEqInjectivity E /\
  context [alpha] (bound_context locals) = Some G /\ VCtxWF E 1 G /\
  forall b,
    read [alpha] (length G) (redex b) = Some (X b b) /\
    read [alpha] (length G) (reduct b) = Some (Y b) /\
    read [alpha] (length G) (output b) = Some (Z b b) /\
    VIsDefEq E 1 G (X b b) (Y b) (Z b b) /\
    forall k,
      whnf (3+k) ds [alpha] locals (redex b) = Accept (reduct b) /\
      infer (2+k) ds [alpha] locals (redex b) = Accept (output b) /\
      infer (1+k) ds [alpha] locals (reduct b) = Accept (output b) /\
      check_defeq (3+k) ds [alpha] locals (redex b) (reduct b) = Accept tt.
Proof.
  intro h. destruct (FibreGate.accepted h) as [_ [-> [r [hist [inj _]]]]].
  split; [exact r|]. split; [exact hist|]. split; [exact inj|].
  split; [reflexivity|]. split; [exact wf_context|].
  intro b. destruct (reads b b) as [_ [x [y z]]].
  split; [exact x|]. split; [exact y|]. split; [exact z|].
  split; [exact (open_iota b)|]. intro k.
  exact (conj (branch_run [] b b (3+k))
    (conj (proj1 (infer_run [] b (2+k)))
      (conj (proj2 (infer_run [] b (1+k))) (checked_run [] b (3+k))))).
Qed.

Print Assumptions reads.
Print Assumptions wf_context.
Print Assumptions open_iota.
Print Assumptions branch_run.
Print Assumptions infer_run.
Print Assumptions checked_run.
Print Assumptions mismatch.
Print Assumptions no_second_rec.
Print Assumptions admitted_both.
