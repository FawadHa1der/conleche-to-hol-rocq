(** One fixed constant-free program. The evaluator's response is
    independent of the block. Preservation of its declarative type in
    the parameterized model is equivalent to satisfiability. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping
  TypingLemmas PatternConfluence EnvDeclTheory.
From Joint Require Import CallReader LimitGate StratChain Universal LabelledProgram
  Unbounded Escape ProgramEscape ProgramCollapse SharedCNF SharedSAT
  Signal SignalClosed.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition bottom := EPi NameAnon BDefault (ESort LZero) (EBVar 0).
Definition redex := EApp (ELam NameAnon BDefault bottom (EBVar 0)) (ESort u).
Definition returns E ds fuel :=
  exists y Y, whnf fuel ds [alpha] empty_context redex = Accept y /\
    read [alpha] 0 y = Some Y /\ VHasType E 1 [] Y strat_bottom.

Lemma reader :
  read [alpha] 0 bottom = Some strat_bottom /\
  read [alpha] 0 redex = Some (wrap generic) /\
  read [alpha] 0 (ESort u) = Some generic.
Proof. repeat split;reflexivity. Qed.

Lemma public ds fuel : whnf fuel ds [alpha] empty_context redex =
  if 2 <=? fuel then Accept (ESort u) else Decline OutOfFuel.
Proof. destruct fuel as [|[|fuel]]; reflexivity. Qed.

Example inference_control :
  infer 10 [] [alpha] empty_context redex = Reject TypeMismatch.
Proof. reflexivity. Qed.

Section Semantic.
Context {d:nat} {f:formula} (sc:scoped d f).
Let E := model d f.
Let wf := VEnvDeclsWF_to_VEnvWF (proj1 (Signal.history sc)).
Let all := proj1 (labelled_iff_universal wf) (proj1 (proj2 (Signal.history sc))).

Theorem input_typed :
  VHasType E 1 [] (wrap generic) strat_bottom /\
  VWHRed E 1 vpat_empty [] (wrap generic) generic.
Proof. exact (conj (program_probe wf all) (unwrap _ _ _ _ _)). Qed.

Theorem output_iff : VHasType E 1 [] generic strat_bottom <-> satisfiable f.
Proof. exact (iff_trans (bottom_sort_test wf) (symbolic sc)). Qed.

Theorem public_iff ds fuel :
  returns E ds fuel <-> 2 <= fuel /\ satisfiable f.
Proof.
  unfold returns. split.
  - intros [y [Y [run [rd t]]]]. rewrite public in run.
    destruct (Nat.leb_spec 2 fuel);[|discriminate]. injection run as <-.
    rewrite (proj2 (proj2 reader)) in rd. injection rd as <-.
    split; [assumption|exact (proj1 output_iff t)].
  - intros [le h]. exists (ESort u),generic. rewrite public,(proj2 (Nat.leb_le _ _) le).
    exact (conj eq_refl (conj (proj2 (proj2 reader)) (proj2 output_iff h))).
Qed.

Theorem preservation_tests :
  (HeadPreserves E <-> satisfiable f) /\
  (ParallelSound E <-> satisfiable f) /\
  (SortedPiCancellation E <-> satisfiable f).
Proof.
  destruct (program_preservation wf all) as [_ [h p]].
  unfold E. rewrite h,p,(proj2 (program_cancellation wf all)).
  rewrite (symbolic sc). tauto.
Qed.
End Semantic.

(** No number of closed-universe judgment tests can replace this one
    symbolic question, even allowing all constants in both blocks. *)
Theorem separate :
  indistinguishable (model 0 []) (model 0 [[]]) /\
  forall ds fuel, 2 <= fuel ->
    returns (model 0 []) ds fuel /\ ~ returns (model 0 [[]]) ds fuel.
Proof.
  assert (a : scoped 0 []) by (intros c []).
  assert (b : scoped 0 [[]]) by (intros c [<-|[]] l []).
  split;[exact (closed_exact a b)|]. intros ds fuel le.
  rewrite (public_iff a),(public_iff b). split.
  - split; [exact le|]. exists (fun _ => false). intros c [].
  - intros [_ [p h]]. destruct (h [] (or_introl eq_refl)) as [l [[] _]].
Qed.

Print Assumptions reader.
Print Assumptions public.
Print Assumptions inference_control.
Print Assumptions input_typed.
Print Assumptions output_iff.
Print Assumptions public_iff.
Print Assumptions preservation_tests.
Print Assumptions separate.
