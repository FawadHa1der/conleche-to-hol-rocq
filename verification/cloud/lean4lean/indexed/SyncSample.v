(** The written selector and the major are computed independently.
    Their delay counts are unrelated, as are the two Boolean choices.
    Both selectors are typed as written, before their beta steps. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker EagerPolicy WhnfPolicy SemanticModel
  DeclarativeTyping TypingLemmas PatternConfluence EnvDeclTheory.
From Joint Require Import ExecutableIota CallReader ArrowReader ArrowMachine
  PrefixMatchBridge PrefixMatchStream BodyChecks Arrows WeakHead LabelledProgram
  LimitDecl LimitHistory LimitDependent LimitGate TwinTyped TwinHead TwinStep TwinCore
  NestedCore SwitchKey SwitchTyping DecisionPaint DecisionCost DecisionTree
  DecisionExamples DecisionChurch.
From Joint Require SwitchControl.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Fixpoint pad k d x :=
  match k with
  | 0 => x
  | S n => EApp (ELam NameAnon BDefault d (EBVar 0)) (pad n d x)
  end.
Fixpoint padded k D X :=
  match k with
  | 0 => X
  | S n => VApp (VLam D (VBVar 0)) (padded n D X)
  end.

Lemma read_pad k d x D X : read [] 0 d = Some D -> read [] 0 x = Some X ->
  read [] 0 (pad k d x) = Some (padded k D X).
Proof.
  intros rd rx. induction k as [|k ih];[exact rx|].
  cbn [pad read]. now rewrite rd,ih.
Qed.

Lemma typed_pad k E D X u :
  VHasType E 0 [] D (VSort u) -> VHasType E 0 [] X D ->
  VHasType E 0 [] (padded k D X) D.
Proof.
  intros d x. induction k as [|k ih];[exact x|].
  pose proof (VHasType_app (VHasType_lam d (@VDF_bvar E 0 _ _ _ (VLookupZero D []))) ih) as h.
  rewrite vinst0_vlift in h. exact h.
Qed.

Lemma raw_pad k d x y : VRTClosure raw x y -> VRTClosure raw (pad k d x) y.
Proof.
  intro r. induction k as [|k ih];[exact r|].
  eapply VRTC_head;[apply raw_root|]. exact ih.
Qed.

(** The same selector type serves as both domains of this Church choice. *)
Definition ballot c :=
  EApp (EApp (SwitchKey.lam (eT one)
    (SwitchKey.lam (eT one) (EBVar (side c 1 0)))) (branch_index true))
    (branch_index false).
Definition index k c := pad k (eT one) (ballot c).

Definition choice c :=
  VApp (VApp (VLam (LimitDecl.T v) (VLam (LimitDecl.T v) (VBVar (side c 1 0))))
    (TwinTyped.tag true v)) (TwinTyped.tag false v).
Definition written k c := padded k (LimitDecl.T v) (choice c).

Lemma index_path k c : VRTClosure raw (index k c) (branch_index c).
Proof.
  apply raw_pad. eapply VRTC_head;[apply raw_app,raw_root|].
  destruct c; (eapply VRTC_head;[apply raw_root|exact VRTC_rfl]).
Qed.

Lemma index_read k c : read [] 0 (index k c) = Some (written k c).
Proof. apply read_pad;[reflexivity|destruct c;reflexivity]. Qed.

(** The guard uses the existing leaf assignment. Padding names the
    selected fibre, leaf zero for true and leaf one for false. *)
Fixpoint guard j b : Arrows.tm Arrows.tree :=
  match j with
  | 0 => choose b
  | S n => app (Arrows.lam (Arrows.leaf (side b 0 1)) (var 0)) (guard n b)
  end.
Definition major j b := test DecisionChurch.p (guard j b).
Definition proof_term j b := padded j (DecisionChurch.fibre b) (DecisionChurch.church b).

Lemma guard_scope j b : Arrows.scoped 2 (guard j b).
Proof. induction j;[destruct b;cbn;intuition lia|]. split;[change (0 < 3);lia|assumption]. Qed.

Lemma guard_ends j b : ends (guard j b) (flag b).
Proof.
  induction j as [|j [r nf]];[apply DecisionExamples.ballot|].
  split;[|exact nf].
  exact (VRTC_head (labelled_head (Arrows.leaf (side b 0 1)) (var 0) (guard j b)) r).
Qed.

Lemma major_path j b : VRTClosure raw (major j b) (TwinStep.ctor b one).
Proof.
  unfold major. rewrite test_image. exists (flag b).
  split;[apply guard_ends|destruct b;reflexivity].
Qed.

Lemma major_read j b : read [] 0 (major j b) = Some (proof_term j b).
Proof.
  assert (eq : major j b = pad j (tag_type b) (test DecisionChurch.p (choose b))).
  { induction j as [|j ih];[reflexivity|]. cbn [pad]. rewrite <-ih. destruct b;reflexivity. }
  rewrite eq. apply read_pad;[destruct b;reflexivity|apply read_choice].
Qed.

Section History.
Context {tr:list VDecl} {E:VEnv} (formed:chunks ds) (state:certified ds tr E).

Lemma index_typed k c : VHasType E 0 [] (written k c) (LimitDecl.T v).
Proof.
  apply (typed_pad k (@selector_type E 0 [] v I)).
  pose proof (@selector_type E 0 [] v I) as A.
  pose proof (@selector_type E 0 [LimitDecl.T v] v I) as B.
  pose proof (SwitchTyping.index state 0 [] true) as l.
  pose proof (SwitchTyping.index state 0 [] false) as r.
  assert (sel : VHasType E 0 [LimitDecl.T v;LimitDecl.T v]
    (VBVar (side c 1 0)) (LimitDecl.T v)).
  { destruct c.
    - exact (@VDF_bvar E 0 _ _ _ (VLookupSucc (LimitDecl.T v) (VLookupZero (LimitDecl.T v) []))).
    - exact (@VDF_bvar E 0 _ _ _ (VLookupZero (LimitDecl.T v) [LimitDecl.T v])). }
  pose proof (VHasType_app (VHasType_lam A (VHasType_lam B sel)) l) as first.
  exact (VHasType_app first r).
Qed.

Lemma major_typed j b : VHasType E 0 [] (proof_term j b) (DecisionChurch.fibre b).
Proof.
  exact (typed_pad j (DecisionChurch.domain formed state [] b)
    (DecisionChurch.typed_choice formed state b)).
Qed.

Theorem independent k c j b :
  (exists I, read [] 0 (index k c) = Some I /\ VHasType E 0 [] I (LimitDecl.T v)) /\
  (exists X, read [] 0 (major j b) = Some X /\ VHasType E 0 [] X (DecisionChurch.fibre b)).
Proof.
  split.
  - exists (written k c). exact (conj (index_read k c) (index_typed k c)).
  - exists (proof_term j b). exact (conj (major_read j b) (major_typed j b)).
Qed.
End History.

(** Isolated costs in the checker's WHNF method. Two Church arguments
    are consumed together. Every additional outer identity costs one. *)
Lemma index_cost k c ps g n :
  whnf_method (checker (S n) ds ps) g (index k c) = timed (S k) n (branch_index c).
Proof.
  assert (work : forall f, core (S f) ds ps g (index k c) = timed (S k) f (branch_index c)).
  { induction k as [|k ih];intros [|f].
    - reflexivity.
    - destruct c;reflexivity.
    - reflexivity.
    - exact (ih f). }
  rewrite DecisionCost.finish;[apply work|].
  rewrite work. unfold timed. destruct (_ <=? _);[right|now left].
  eexists. split;[reflexivity|]. destruct c;split;reflexivity.
Qed.

Lemma major_cost j b ps g n :
  whnf_method (checker (S n) ds ps) g (major j b) =
    timed (S j) n (TwinStep.ctor b one).
Proof.
  assert (work : forall f, core (S f) ds ps g (major j b) = timed (S j) f (TwinStep.ctor b one)).
  { induction j as [|j ih];intros [|f].
    - reflexivity.
    - destruct b;reflexivity.
    - reflexivity.
    - exact (ih f). }
  rewrite DecisionCost.finish;[apply work|].
  rewrite work. unfold timed. destruct (_ <=? _);[right|now left].
  eexists. split;[reflexivity|]. destruct b;split;reflexivity.
Qed.

(** Inside the eliminator only the major is forced. The core equation
    is uniform even for an arbitrary expression in the index slot. *)
Theorem dispatch i l r j b ps g n :
  core (S (S n)) ds ps g (TwinStep.call one select l r i (major j b)) =
  if S j <=? n then core n ds ps g (side b l r) else Decline OutOfFuel.
Proof.
  etransitivity;[exact (@TwinCore.run ds ps g twin one eq_refl select l r i (major j b) [] n)|].
  unfold core_to_constructor. rewrite major_cost. unfold timed.
  destruct (S j <=? n);[|reflexivity].
  destruct b;[exact (@TwinCore.arm ds ps g one select l r i (major j true) [] n true)|
    exact (@TwinCore.arm ds ps g one select l r i (major j false) [] n false)].
Qed.

(** Two identical, well-typed arms isolate the cost of forcing the major.
    The public threshold is independent of both the index and its cost. *)
Definition sample k c j b := TwinStep.call one select SwitchControl.value SwitchControl.value
  (index k c) (major j b).

Theorem public k c j b f :
  whnf f ds [] empty_context (sample k c j b) = timed (3+j) f SwitchControl.value.
Proof.
  assert (rd : exists X, read [] 0 (sample k c j b) = Some X).
  { cbn [sample TwinStep.call read]. rewrite index_read,major_read. eexists;reflexivity. }
  destruct rd as [X rx]. destruct f as [|f];[reflexivity|].
  assert (work : core (S f) ds [] empty_context (sample k c j b) =
      timed (3+j) (S f) SwitchControl.value).
  { destruct f as [|n];[reflexivity|]. unfold sample. rewrite dispatch.
    unfold timed. change (3+j <=? S (S n)) with (S j <=? n).
    destruct (Nat.leb_spec (S j) n);[|reflexivity].
    destruct b,n;try lia;reflexivity. }
  unfold whnf. rewrite (read_supported rx ds). rewrite DecisionCost.finish;[exact work|].
  rewrite work. unfold timed. destruct (_ <=? _);[right|now left].
  exists SwitchControl.value. split;[reflexivity|split;reflexivity].
Qed.

Print Assumptions read_pad.
Print Assumptions typed_pad.
Print Assumptions raw_pad.
Print Assumptions index_path.
Print Assumptions index_read.
Print Assumptions guard_scope.
Print Assumptions guard_ends.
Print Assumptions major_path.
Print Assumptions major_read.
Print Assumptions index_typed.
Print Assumptions major_typed.
Print Assumptions independent.
Print Assumptions index_cost.
Print Assumptions major_cost.
Print Assumptions dispatch.
Print Assumptions public.
