(** Even the normalizing self-application I I can have no type at all
    in the accepted history. On exactly the same syntax, every arrow
    tree is a declarative type in the two-recursor history. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping TypingLemmas
  StrongTyping PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import Arrows StratChain Universal LabelledProgram CallReader
  ArrowReader ArrowMachine.
From Joint Require LimitGate LimitTelescope LimitDependent FibreGate MultiDecl MultiExample.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition bottom (_:nat) := EPi NameAnon BDefault (ESort LZero) (EBVar 0).
Definition B (_:nat) := strat_bottom.
Definition ident (a:tree) := lam a (var 0).
Definition self a := app (ident a) (ident a).
Definition code a := emit bottom (self a).
Definition A a := read_tree B a.
Definition fn a := VLam (A a) (VBVar 0).
Definition call a := VApp (fn a) (fn a).
Definition trial := code (leaf 0).
Definition view env n := infer n env [] empty_context trial.

Lemma readable : reads [] 0 bottom B.
Proof. intro i. reflexivity. Qed.

Lemma projected a : read [] 0 (code a) = Some (call a).
Proof. exact (emit_read (t:=self a) readable (conj (le_n 1) (le_n 1))). Qed.

Lemma tree_supported env a : core_supported env (code a) = true.
Proof. exact (read_supported (projected a) env). Qed.

Theorem reduces env a n : whnf n env [] empty_context (code a) =
  if 2 <=? n then Accept (emit bottom (ident a)) else Decline OutOfFuel.
Proof.
  destruct n as [|[|n]]; [reflexivity| |]; unfold whnf; rewrite tree_supported; reflexivity.
Qed.

Theorem no_cycle E U G : VEnvWF E -> DefEqInjectivity E -> VCtxWF E U G ->
  forall a C, ~ VIsDefEqU E U G (A a) (VForallE (A a) C).
Proof.
  intros wf inj wg a. induction a; intros C h.
  - change (VIsDefEqU E U G (VForallE (VSort VLZero) (VBVar 0))
      (VForallE strat_bottom C)) in h.
    destruct (VIsDefEqU_forallE_inv wf inj wg h) as [[u clash] _].
    exact (defeq_sort_forallE_inv inj wg (ex_intro _ _ clash)).
  - change (VIsDefEqU E U G (VForallE (A a1) (vlift (A a2)))
      (VForallE (A (arr a1 a2)) C)) in h.
    destruct (VIsDefEqU_forallE_inv wf inj wg h) as [[u clash] _].
    exact (IHa1 (vlift (A a2)) (ex_intro _ _ clash)).
Qed.

Theorem untypable E U G : VEnvWF E -> DefEqInjectivity E -> VCtxWF E U G ->
  forall a T, ~ VHasType E U G (call a) T.
Proof.
  intros wf inj wg a T h.
  assert (ty : VHasType E U G (A a) (VSort VLZero)) by
    exact (tree_forms a wf (fun _ => strat_bottom_typed E U G)).
  assert (id : VHasType E U G (fn a) (VForallE (A a) (vlift (A a))))
    by exact (VHasType_lam ty (@VDF_bvar E U _ _ _ (VLookupZero (A a) G))).
  destruct (VHasType_app_inv wf wg h) as [D [R [f x]]].
  destruct (VIsDefEqU_forallE_inv wf inj wg (VIsDefEq_uniqU wf inj wg f id))
    as [[u dom] _].
  exact (no_cycle wf inj wg
    (VIsDefEq_uniqU wf inj wg (VDF_defeqDF dom x) id)).
Qed.

Definition decline_or_reject {X} n : result X :=
  if 6 <=? n then Reject TypeMismatch else Decline OutOfFuel.

Theorem mismatch n :
  view [] n = decline_or_reject n /\ view LimitGate.block n = decline_or_reject n.
Proof. destruct n as [|[|[|[|[|[|n]]]]]]; split; reflexivity. Qed.

Definition sanity env n z :=
  check_defeq n env [] empty_context trial z.

Theorem compare n z :
  sanity [] n z = decline_or_reject n /\
  sanity LimitGate.block n z = decline_or_reject n.
Proof.
  unfold sanity,check_defeq,trial.
  destruct (mismatch n) as [e g]. unfold view,trial in e,g. rewrite e,g.
  unfold decline_or_reject. destruct (6 <=? n); split; reflexivity.
Qed.

Definition raw env n := defeq n env [] empty_context trial (emit bottom (ident (leaf 0))).

Definition raw_result n := if 6 <=? n then Accept false else Decline OutOfFuel.
Theorem raw_false n :
  raw [] n = raw_result n /\ raw LimitGate.block n = raw_result n.
Proof. destruct n as [|[|[|[|[|[|n]]]]]];split;reflexivity. Qed.

Definition unchecked env n e := infer_type_method (checker n env []) empty_context e.
Definition right := emit bottom (ident (leaf 0)).

Definition arrow := etch bottom (arr (leaf 0) (leaf 0)).
Definition plain := emit bottom (app (ident (arr (leaf 0) (leaf 0))) (ident (leaf 0))).
Definition infer_plain env n := infer n env [] empty_context plain.
Definition check_plain env n := check_defeq n env [] empty_context plain right.
Definition raw_plain env n := defeq n env [] empty_context plain right.

(** The raw comparator compares two different inferred types before
    normalizing the call. Its proof-irrelevance path uses inference
    with application checks disabled. *)
Theorem type_only env n :
  unchecked env n trial =
    (if 2 <=? n then Accept (bottom 0) else Decline OutOfFuel) /\
  unchecked env n right =
    (if 1 <=? n then Accept arrow else Decline OutOfFuel).
Proof. destruct n as [|[|n]];split;reflexivity. Qed.

Definition shortcut env n :=
  core_proof_irrel (inference_only (checker n env [])) n empty_context trial right.
Theorem early_exit n :
  let r := if 5 <=? n then Accept (Some false) else Decline OutOfFuel in
  shortcut [] n = r /\ shortcut LimitGate.block n = r.
Proof. destruct n as [|[|[|[|[|n]]]]];split;reflexivity. Qed.

(** Change only the outer identity's binder to bottom -> bottom.
    The reduct stays the same, but checked comparison now succeeds. *)
Theorem retag env n :
  whnf n env [] empty_context plain =
    (if 2 <=? n then Accept right else Decline OutOfFuel) /\
  infer_plain env n = (if 2 <=? n then Accept arrow else Decline OutOfFuel) /\
  raw_plain env n = (if 3 <=? n then Accept true else Decline OutOfFuel) /\
  check_plain env n = (if 3 <=? n then Accept tt else Decline OutOfFuel).
Proof. destruct n as [|[|[|n]]];repeat split;reflexivity. Qed.

Theorem retag_checked E U G a : VEnvWF E ->
  VIsDefEq E U G (VApp (fn (arr a a)) (fn a)) (fn a) (A (arr a a)).
Proof.
  intro wf.
  assert (ty : VHasType E U G (A a) (VSort VLZero)) by
    exact (tree_forms a wf (fun _ => strat_bottom_typed E U G)).
  assert (id : VHasType E U G (fn a) (A (arr a a)))
    by exact (VHasType_lam ty (@VDF_bvar E U _ _ _ (VLookupZero (A a) G))).
  pose proof (VDF_beta (@VDF_bvar E U _ _ _ (VLookupZero (A (arr a a)) G)) id) as step.
  rewrite vinst0_vlift in step.
  change (vinst0 (VBVar 0) (fn a)) with (vliftN 0 0 (fn a)) in step.
  now rewrite vliftN_zero in step.
Qed.

Lemma self_scoped a : Arrows.scoped 0 (self a).
Proof. exact (conj (le_n 1) (le_n 1)). Qed.

Theorem accepted_contrast fuel recs ds :
  LimitGate.attempt fuel recs = Accept ds ->
  let E := LimitTelescope.env VLZero in
  ds = LimitGate.block /\
  (forall a T, ~ VHasType E 0 [] (call a) T) /\
  (forall a, VIsDefEq E 0 [] (VApp (fn (arr a a)) (fn a)) (fn a) (A (arr a a))) /\
  (forall n, view ds n = decline_or_reject n /\ raw ds n = raw_result n /\
      sanity ds n right = decline_or_reject n /\
      check_plain ds n = (if 3 <=? n then Accept tt else Decline OutOfFuel)).
Proof.
  intros ok E.
  destruct (FibreGate.accepted ok) as [_ [-> [_ [hist [inj _]]]]].
  pose proof (VEnvDeclsWF_to_VEnvWF hist) as wf.
  split; [reflexivity|].
  split; [exact (@untypable E 0 [] wf inj I)|].
  split; [intro a; exact (@retag_checked E 0 [] a wf)|].
  intro n. exact (conj (proj2 (mismatch n)) (conj (proj2 (raw_false n))
    (conj (proj2 (compare n right)) (proj2 (proj2 (proj2 (retag LimitGate.block n))))))).
Qed.

(** The joint declarative history uses the very same reader outputs.
    Its hypotheses differ from those of the executable experiments. *)
Theorem joint_typing a T :
  let E := MultiDecl.world MultiExample.both in
  read [] 0 (code a) = Some (call a) /\
  read [] 0 (emit bottom (ident a)) = Some (fn a) /\
  read [] 0 (etch bottom T) = Some (A T) /\
  VHasType E 0 [] (call a) (A T) /\ VHasType E 0 [] (fn a) (A T).
Proof.
  intro E.
  destruct MultiExample.numerical_boost as [_ [_ [_ [_ [all _]]]]].
  assert (every : forall t, Arrows.scoped 0 t ->
      VHasType E 0 [] (labelled B t) (A T)).
  { intros t sc.
    destruct (all [] [] 0 t bottom B T I readable (le_n 0)
      ltac:(intros i h;lia) sc (fun _ => strat_bottom_typed E 0 []))
      as (x & X & u & v & h).
    cbn [length] in u,v.
    rewrite (emit_read readable sc) in u. rewrite (etch_read T readable) in v.
    injection u as <-. injection v as <-. exact h. }
  split; [apply projected|]. split; [apply (emit_read (t:=ident a) readable (le_n 1))|].
  split; [exact (etch_read T readable)|].
  exact (conj (every _ (self_scoped a)) (every (ident a) (le_n 1))).
Qed.

Corollary joint_equality a T :
  VIsDefEq (MultiDecl.world MultiExample.both) 0 [] (call a) (fn a) (A T).
Proof.
  destruct (joint_typing a T) as [_ [_ [_ [x y]]]].
  pose proof (VEnvDeclsWF_to_VEnvWF (proj1 MultiExample.numerical_boost)) as wf.
  exact (VDF_proofIrrel (tree_forms T wf (fun _ => strat_bottom_typed _ 0 [])) x y).
Qed.

(** The erased program and its exact reduction behavior agree. The
    annotation changes both the executable and declarative judgments. *)
Theorem same_program a :
  let t := app (ident (arr a a)) (ident a) in
  forget t = forget (self a) /\
  read [] 0 (emit bottom t) = Some (VApp (fn (arr a a)) (fn a)) /\
  forall env n, whnf n env [] empty_context (emit bottom t) =
    whnf n env [] empty_context (code a).
Proof.
  intro t. assert (r : read [] 0 (emit bottom t) = Some (VApp (fn (arr a a)) (fn a)))
    by exact (emit_read (t:=t) readable (conj (le_n 1) (le_n 1))).
  split; [reflexivity|]. split; [exact r|].
  intros env n. rewrite reduces.
  destruct n as [|[|n]]; [reflexivity| |]; unfold whnf; rewrite (read_supported r env); reflexivity.
Qed.

(** Over the closed bottom leaf, equality of arrow annotations is
    completely structural. Left and right subtrees both matter. *)
Lemma stationary a : forall k, vliftN 1 k (A a) = A a.
Proof.
  induction a; intro k; [reflexivity|].
  change (vliftN 1 k (VForallE (A a1) (vlift (A a2))) =
    VForallE (A a1) (vlift (A a2))).
  unfold vlift. rewrite IHa2. cbn [vliftN]. now rewrite IHa1,IHa2.
Qed.

Lemma formed E U G a : VEnvWF E -> VHasType E U G (A a) (VSort VLZero).
Proof. intro wf. exact (tree_forms a wf (fun _ => strat_bottom_typed E U G)). Qed.

Lemma syntactic E U : VEnvWF E -> DefEqInjectivity E ->
  forall a b G, VCtxWF E U G -> VIsDefEqU E U G (A a) (A b) -> A a = A b.
Proof.
  intros wf inj. induction a as [i|l ih r jh]; intros [j|m n] G wg eq; [reflexivity| | |].
  - change (VIsDefEqU E U G strat_bottom (VForallE (A m) (vlift (A n)))) in eq.
    destruct (VIsDefEqU_forallE_inv wf inj wg eq) as [[u clash] _].
    destruct m; exact (False_rect _ (defeq_sort_forallE_inv inj wg (ex_intro _ _ clash))).
  - change (VIsDefEqU E U G (VForallE (A l) (vlift (A r))) strat_bottom) in eq.
    destruct (VIsDefEqU_forallE_inv wf inj wg eq) as [[u clash] _].
    destruct l; exact (False_rect _ (defeq_sort_forallE_inv inj wg
      (ex_intro _ _ (VDF_symm clash)))).
  - change (VIsDefEqU E U G (VForallE (A l) (vlift (A r)))
      (VForallE (A m) (vlift (A n)))) in eq.
    destruct (VIsDefEqU_forallE_inv wf inj wg eq) as [[u x] [v y]].
    unfold vlift in y. rewrite !stationary in y.
    assert (ext : VCtxWF E U (A l::G)) by
      (split; [exact wg|exists VLZero;apply formed;assumption]).
    change (VForallE (A l) (vlift (A r)) = VForallE (A m) (vlift (A n))).
    now rewrite (ih m G wg (ex_intro _ _ x)), (jh n _ ext (ex_intro _ _ y)).
Qed.

Theorem exact_application E U G a b :
  VEnvWF E -> DefEqInjectivity E -> VCtxWF E U G ->
  (VExprWF E U G (VApp (fn a) (fn b)) <-> A a = A (arr b b)).
Proof.
  intros wf inj wg.
  assert (id : forall c, VHasType E U G (fn c) (VForallE (A c) (vlift (A c))))
    by (intro c; exact (VHasType_lam (formed U G c wf) (@VDF_bvar E U _ _ _ (VLookupZero (A c) G)))).
  split.
  - intros [T h]. destruct (VHasType_app_inv wf wg h) as [D [R [f x]]].
    destruct (VIsDefEqU_forallE_inv wf inj wg (VIsDefEq_uniqU wf inj wg f (id a)))
      as [[u dom] _].
    exact (@syntactic E U wf inj a (arr b b) G wg
      (VIsDefEq_uniqU wf inj wg (VDF_defeqDF dom x) (id b))).
  - intro h. unfold fn. rewrite h.
    eexists. exact (VIsDefEq_refl_l (@retag_checked E U G b wf)).
Qed.

Fixpoint same_shape a b :=
  match a,b with
  | leaf _,leaf _ => true
  | arr l r,arr m n => andb (same_shape l m) (same_shape r n)
  | _,_ => false
  end.

Lemma shape_exact a b : same_shape a b = true <-> A a = A b.
Proof.
  revert b. induction a as [i|l ih r jh]; intros [j|m n].
  - split;reflexivity.
  - destruct m;split;discriminate.
  - destruct l;split;discriminate.
  - cbn [same_shape]. rewrite Bool.andb_true_iff, ih, jh.
    change (A l = A m /\ A r = A n <->
      VForallE (A l) (vlift (A r)) = VForallE (A m) (vlift (A n))).
    unfold vlift. rewrite !stationary. split; [intros [-> ->]; reflexivity|].
    injection 1. auto.
Qed.

Corollary decide_application E U G a b :
  VEnvWF E -> DefEqInjectivity E -> VCtxWF E U G ->
  (VExprWF E U G (VApp (fn a) (fn b)) <-> same_shape a (arr b b) = true).
Proof.
  intros wf inj wg. rewrite shape_exact. exact (@exact_application E U G a b wf inj wg).
Qed.

Print Assumptions readable.
Print Assumptions projected.
Print Assumptions tree_supported.
Print Assumptions reduces.
Print Assumptions no_cycle.
Print Assumptions untypable.
Print Assumptions mismatch.
Print Assumptions compare.
Print Assumptions raw_false.
Print Assumptions type_only.
Print Assumptions early_exit.
Print Assumptions retag.
Print Assumptions retag_checked.
Print Assumptions self_scoped.
Print Assumptions accepted_contrast.
Print Assumptions joint_typing.
Print Assumptions joint_equality.
Print Assumptions same_program.
Print Assumptions stationary.
Print Assumptions formed.
Print Assumptions syntactic.
Print Assumptions exact_application.
Print Assumptions shape_exact.
Print Assumptions decide_application.
