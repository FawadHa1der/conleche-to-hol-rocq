(** A semantic converse to the backward-reference invariant.
    Check declarations in their own prefix, not in the final table.
    The one bound argument has an arbitrary bottom-tree type. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations SemanticModel
  DeclarativeTyping TypingLemmas StrongTyping PatternConfluence EnvDeclTheory
  InjectivityPreservation.
From Joint Require Import Arrows LabelledProgram CallReader BottomWorld BottomView
  PrefixMatchAlias PrefixMatch PrefixMatchBridge PrefixMatchStream MotiveDeclHistory
  SeedTower ComposeData ComposeTable.
From Joint Require BottomAdmit BottomHistory SeedAdmit SeedDelta.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Fixpoint invoke (w:word) (x:VExpr) :=
  match w with
  | []=>x
  | i::u=>VApp (VConst (index i) []) (invoke u x)
  end.
Definition fn a w := VLam (A a) (invoke w (VBVar 0)).

Lemma read_calls w t k x :
  read [] k t=Some x -> read [] k (calls w t)=Some (invoke w x).
Proof.
  intros eq. induction w as [|i u ih];[exact eq|].
  change (read [] k (EApp (EConst (index i) []) (calls u t))=Some (invoke (i::u) x)).
  cbn [read]. rewrite ih. reflexivity.
Qed.
Lemma read_value a w : read [] 0 (value a w)=Some (fn a w).
Proof.
  unfold value. cbn [read].
  rewrite BottomAdmit.read_header,(@read_calls w (EBVar 0) 1 (VBVar 0) eq_refl).
  reflexivity.
Qed.

Lemma pieces a gs : chunks (table a gs).
Proof. induction gs;[apply nil_ok|now apply constant_ok]. Qed.

Section Given.
Variables (a:Arrows.tree) (gs:graph) (tr:list VDecl) (E:VEnv).
Hypothesis state:certified (table a gs) tr E.
Let wf:=VEnvDeclsWF_to_VEnvWF (history state).

Lemma variable G : VHasType E 0 (telescope (a::G)) (VBVar 0) (A a).
Proof. apply VHasType_bvar. exact (@at_slot (a::G) 0 a eq_refl). Qed.

Lemma checked G w x : below (length gs) w ->
  VHasType E 0 (telescope G) x (A a) ->
  VHasType E 0 (telescope G) (invoke w x) (A a).
Proof.
  intro bounded. induction bounded as [|i w lt _ ih];intro ty;[exact ty|].
  destruct (@ComposeTable.lookup a gs i lt) as [u one].
  pose proof (@SeedDelta.constant _ tr E G state (index i) exposed (D a) _ one) as head.
  unfold D in head. rewrite fork in head.
  pose proof (VHasType_app head (ih ty)) as app. now rewrite fixed in app.
Qed.

Lemma necessary G w x : VExprWF E 0 (telescope G) (invoke w x) -> below (length gs) w.
Proof.
  induction w as [|i u ih];[intro;constructor|].
  intros [T ty]. cbn [invoke] in ty.
  pose proof (BottomWorld.valid wf 0 G) as ctx.
  destruct (VHasType_app_inv wf ctx ty) as (X & Y & head & arg).
  constructor;[|exact (ih (ex_intro _ _ arg))].
  destruct (VHasType_const_inv wf ctx head) as [c [found _]].
  apply Nat.nle_gt. intro bad.
  pose proof (proj1 (all_names (proj1 (proj2 (recover state))) (index i))
    (@fresh a gs i bad)) as gone. congruence.
Qed.

Theorem abstraction w :
  VHasType E 0 [] (fn a w) (A (D a)) <-> below (length gs) w.
Proof.
  split.
  - intro ty. exact (@necessary [a] w (VBVar 0)
      (proj2 (VHasType_lam_inv wf (BottomWorld.valid wf 0 []) ty))).
  - intro bounded. unfold D. rewrite fork.
    exact (VHasType_lam (formed wf 0 [] a) (@checked [a] w _ bounded (variable []))).
Qed.
End Given.

Theorem extension a gs tr E w : certified (table a gs) tr E ->
  (certifiable (table a (w::gs)) <-> below (length gs) w).
Proof.
  intro state. rewrite <- (@abstraction a gs tr E state w).
  exact (certificate_iff state (@fresh a gs (length gs) (Nat.le_refl _))
    (BottomAdmit.read_header (D a)) (read_value a w) (s:=exposed) ltac:(discriminate)).
Qed.

Theorem cert a gs : certifiable (table a gs) <-> valid gs.
Proof.
  induction gs as [|w gs ih].
  - split;[exact (fun _=>I)|]. intro. exists [],venv_empty. apply PrefixMatchBridge.start.
  - split.
    + intro whole.
      pose proof (proj1 (@SeedAdmit.peel (table a gs) (index (length gs)) exposed
        (D a) (value a w) (realize whole))) as real.
      pose proof (proj2 (BottomHistory.validation (pieces a gs)) real) as prefix.
      split;[|now apply ih]. destruct prefix as (tr & E & state).
      exact (proj1 (@extension a gs tr E w state) whole).
    + intros [bounded good]. destruct (proj2 ih good) as (tr & E & state).
      exact (proj2 (@extension a gs tr E w state) bounded).
Qed.

Theorem realized a gs : realizable (table a gs) <-> valid gs.
Proof. rewrite <- (BottomHistory.validation (pieces a gs)). apply cert. Qed.

Theorem applied a gs tr E G w x : certified (table a gs) tr E ->
  VHasType E 0 (telescope G) x (A a) ->
  (VHasType E 0 (telescope G) (invoke w x) (A a) <-> below (length gs) w).
Proof.
  intros state arg. split.
  - intro ty. exact (@necessary a gs tr E state G w x (ex_intro _ _ ty)).
  - intro ok. exact (@checked a gs tr E state G w x ok arg).
Qed.

Lemma identity E G b : VEnvWF E ->
  VHasType E 0 (telescope G) (VLam (A b) (VBVar 0)) (A (D b)).
Proof.
  intro wf. unfold D. rewrite fork.
  apply (VHasType_lam (formed wf 0 _ b)).
  apply VHasType_bvar. exact (@at_slot (b::G) 0 b eq_refl).
Qed.

Theorem program b gs w :
  (exists tr E, certified (table (D b) gs) tr E /\
      VHasType E 0 [] (invoke w (VLam (A b) (VBVar 0))) (A (D b))) <->
    valid gs /\ below (length gs) w.
Proof.
  assert (both:forall tr E, certified (table (D b) gs) tr E ->
    (VHasType E 0 [] (invoke w (VLam (A b) (VBVar 0))) (A (D b)) <-> below (length gs) w)).
  { intros tr E state. exact (@applied _ _ _ _ [] w _ state
      (@identity E [] b (VEnvDeclsWF_to_VEnvWF (history state)))). }
  split.
  - intros (tr & E & state & ty).
    exact (conj (proj1 (cert (D b) gs) (ex_intro _ tr (ex_intro _ E state)))
      (proj1 (both _ _ state) ty)).
  - intros [good ok]. destruct (proj2 (cert (D b) gs) good) as (tr & E & state).
    exists tr,E. exact (conj state (proj2 (both _ _ state) ok)).
Qed.

Print Assumptions read_calls.
Print Assumptions read_value.
Print Assumptions pieces.
Print Assumptions variable.
Print Assumptions checked.
Print Assumptions necessary.
Print Assumptions abstraction.
Print Assumptions extension.
Print Assumptions cert.
Print Assumptions realized.
Print Assumptions applied.
Print Assumptions identity.
Print Assumptions program.
