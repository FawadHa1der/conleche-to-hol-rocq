(** Complete cost table, with vacuous arity zero, and a machine for
    arbitrary unary levels requiring no successor-depth bound. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import SemanticModel.
From Joint Require Import SharedLevel OriginAxis ZeroFace ZeroFaceLive AxisPrefix
  AxisPrefixDetect AxisPrefixNormal HiddenModel HiddenCount HiddenSolve.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.
From Joint Require Import UnaryTest UnaryLower HiddenUpper.

Definition shallow_machine : machine 2 :=
  query [] (fun c => query [1] (fun a => stop (a <=? S c))).
Definition full_machine : machine 3 :=
  query [] (fun c => query [1] (fun a => query [2] (fun b => stop (test c a b)))).

Theorem unbounded v : vlevel_wf 1 v -> run full_machine v = recognize 1 v.
Proof. intro wf. symmetry. exact (UnaryTest.exact wf). Qed.

Definition minimum U d :=
  match U with
  | 0 => 0
  | 1 => match d with 0 => 0 | 1 => 2 | _ => 3 end
  | _ => calls U d
  end.
Definition ceiling U d :=
  match U with 0 => 0 | 1 => Nat.min 2 d | _ => d + 2 end.

Theorem small U d :
  U <= 1 -> exists t:machine (minimum U d), limited (ceiling U d) t /\ solves_at U d t.
Proof.
  intros le. destruct U as [|[|U]];[| |lia].
  - exists (stop true). split;[exact I|]. intros v wf dep. symmetry.
    apply (proj2 (detect wf)). intros xs gt.
    pose proof (@mono 0 v xs [] wf ltac:(intros;lia)). lia.
  - destruct d as [|[|d]].
    + exists (stop true). split;[exact I|].
      intros v wf dep. exact (@HiddenHeight.trivial 1 ltac:(lia) v wf ltac:(lia)).
    + exists shallow_machine. split.
      * split;[constructor|]. intro c. split;[repeat constructor|intros;exact I].
      * intros v wf dep. symmetry. exact (shallow wf dep).
    + exists full_machine. split.
      * split;[constructor|]. intro c. split;[repeat constructor|].
        intro a. split;[repeat constructor|intros;exact I].
      * intros v wf dep. exact (unbounded wf).
Qed.

Theorem spectrum U d n h :
  ((exists t:machine n, limited h t /\ solves_at U d t) <->
    minimum U d <= n /\ ceiling U d <= h).
Proof.
  destruct (Nat.le_gt_cases U 1) as [lt|gt].
  - split.
    + intros [t [low ok]]. destruct U as [|[|U]];[cbn;lia| |lia].
      destruct d as [|[|d]].
      * cbn. lia.
      * exact (@necessity false 1 h n t (le_n _) low ok).
      * exact (@necessity true (S (S d)) h n t ltac:(cbn;lia) low ok).
    + intros [le tall]. induction le as [|n le ih].
      * destruct (@small U d lt) as [t [cap ok]]. exists t. exact (conj (relax cap tall) ok).
      * destruct ih as [t [cap ok]]. exists (query [] (fun _ => t)).
        split;[split;[constructor|auto]|exact ok].
  - destruct U as [|[|U]];try lia. exact (@HiddenSolve.spectrum (S (S U)) d n h gt).
Qed.

Definition recognizes U d n (t:machine n) := forall v, vlevel_wf U v -> depth v <= d ->
  (run t v = true <-> exists w, vlevel_wf U w /\ simple w = true /\ vlevel_equiv v w).

Theorem semantics U d n (t:machine n) : recognizes U d t <-> solves_at U d t.
Proof.
  split;intros ok v wf dep.
  - apply eq_true_iff_eq. rewrite (ok v wf dep). symmetry. exact (eliminate wf).
  - rewrite (ok v wf dep). exact (eliminate wf).
Qed.

Theorem cost U d n h :
  ((exists t:machine n, limited h t /\ recognizes U d t) <->
    minimum U d <= n /\ ceiling U d <= h).
Proof.
  rewrite <- spectrum. split;intros [t [cap ok]];exists t;split;try assumption;now apply semantics.
Qed.

Print Assumptions unbounded.
Print Assumptions small.
Print Assumptions spectrum.
Print Assumptions semantics.
Print Assumptions cost.
