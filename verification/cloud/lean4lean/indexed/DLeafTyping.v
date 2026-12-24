(** Declarative exactness for the whole pattern algebra. The written
    bit must equal the constructor even for a constant motive. Two
    distinct patterns can coincide at the selected endpoint. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping TypingLemmas
  StrongTyping PatternConfluence EnvDeclTheory Inductive InjectivityPreservation.
From Joint Require Import Singleton ExecutableIota CallReader ArrowReader ArrowMachine
  PrefixMatchBridge PrefixMatchStream LimitDecl LimitHistory LimitDependent
  LimitGate LimitTelescope TwinTyped TwinHead TwinStep TwinCore BodyChecks
  Arrows WeakHead LabelledProgram ReadSubBeta JointPatterns JointNormal JointRest
  SwitchKey SwitchTyping DecisionPaint DecisionCost DecisionTree DecisionActive
  DecisionTrace NestedCore JointRoute DecisionTyping DecisionIndex SyncTyping
  JointPublic DecisionChurch SyncSample ShapeBase DLeafBase.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require MotiveDecl.
From Joint Require Import DLeafDecl DLeafExact.
From Joint Require DecisionRigid.

From Joint Require TwinSpectrumOpen ShapeDecl ShapeDeclExact MotiveDeclExact.

From Joint Require Import DLeafAlgebra.

From Joint Require Import DLeafPattern DLeafFamily.

Section History.
Context {tr:list VDecl} {E:VEnv} (formed:chunks ds) (state:certified ds tr E).
Let wf := VEnvDeclsWF_to_VEnvWF (PrefixMatchBridge.history state).
Let inj := safe state.
Let info := TwinHead.recorded formed state (rec_present twin).
Let base := proj1 info.
Let head := proj1 (proj2 info).
Let ctx : VCtxWF E 0 [] := I.


Lemma intro_answer t b : VHasType E 0 [] (answer t b) (header (instantiate t b)).
Proof.
  pose proof (VHasType_lam (proposition formed state (instantiate t b) [])
    (@VDF_bvar E 0 _ _ _ (VLookupZero (denote (instantiate t b)) []))) as fn.
  unfold vlift in fn. rewrite DLeafAlgebra.stable in fn. exact fn.
Qed.

Lemma open_prop t G p : VLookup G p (LimitDecl.T v) ->
   VHasType E 0 G (view t p) (VSort VLZero).
Proof.
  revert G p. induction t as [|b|a ia|x ix y iy];intros G p look.
  - exact (VHasType_app (@family_type E (knowsB base) 0 v I G) (@VDF_bvar E 0 _ _ _ look)).
  - exact (DecisionChurch.domain formed state G b).
  - apply cell_prop.
    + now apply ia.
    + apply ia. exact (VLookupSucc _ look).
    + unfold vlift. apply shift. lia.
  - apply MotiveDeclExact.implication;[now apply ix|].
    apply iy. exact (VLookupSucc _ look).
Qed.

Lemma body t : VHasType E 0 [LimitDecl.T v]
  (VLam (H (VBVar 0)) (view (product t t) 1))
  (VForallE (H (VBVar 0)) (VSort VLZero)).
Proof.
  pose proof (VHasType_app (@family_type E (knowsB base) 0 v I _)
    (@VDF_bvar E 0 _ _ _ (VLookupZero (LimitDecl.T v) []))) as h.
  apply (VHasType_lam h). apply open_prop.
  exact (VLookupSucc (H (VBVar 0)) (VLookupZero (LimitDecl.T v) [])).
Qed.

Lemma minor t b : VIsDefEq E 0 [] (VApp (VApp (D t) (TwinTyped.tag b v)) (TwinTyped.leaf b v))
    (header (instantiate t b)) (VSort VLZero).
Proof.
  pose proof (VDF_beta (body t) (SwitchTyping.index state 0 [] b)) as e.
  pose proof (@constructor_type E base 0 [] b v I) as a.
  pose proof (proposition formed state (arrow (instantiate t b) (instantiate t b)) [DecisionChurch.fibre b]) as f.
  pose proof (VDF_beta f a) as g.
  unfold vinst0 in g. rewrite DLeafPattern.fixed in g.
  unfold vinst0 in e. cbn [vinst] in e. rewrite DLeafPattern.specialize in e.
  destruct b;exact (VDF_trans (VDF_appDF e a) g).
Qed.

Lemma typable t k b j : VExprWF E 0 [] (term t k b j b).
Proof.
  apply (ShapeDeclExact.saturated formed state).
  - exact (VHasType_lam (@selector_type E 0 [] v I) (body t)).
  - exact (VDF_defeqDF (VDF_symm (minor t true)) (intro_answer t true)).
  - exact (VDF_defeqDF (VDF_symm (minor t false)) (intro_answer t false)).
  - exact (index_typed state k b).
  - exact (VDF_defeqDF (VDF_symm (@MotiveDeclExact.align _ _ formed state k b))
      (major_typed formed state j b)).
Qed.

Theorem exact_wf t k c j b : VExprWF E 0 [] (term t k c j b) <-> c = b.
Proof.
  split.
  - intros [A ty]. destruct (TwinTyped.telescope wf inj head ctx ty)
      as (_ & _ & _ & _ & _ & ht & _).
    exact (@MotiveDeclExact.clash _ _ formed state _ _ (VIsDefEq_uniqU wf inj ctx (VDF_defeqDF (@MotiveDeclExact.align _ _ formed state k c) ht)
      (major_typed formed state j b))).
  - intros ->. apply typable.
Qed.

Lemma reduce t k b j : VIsDefEq E 0 [] (term t k b j b) (answer t b) (header (instantiate t b)).
Proof.
  exact (SyncTyping.cast formed state (route t k b j b) (typable t k b j) (intro_answer t b)).
Qed.


Lemma rigid x y : VIsDefEqU E 0 [] (header x) (header y) <-> x = y.
Proof.
  unfold header. rewrite (DLeafAlgebra.free formed state _ _ ctx).
  split;congruence.
Qed.

Theorem cross_type t x k c j b :
  VHasType E 0 [] (term t k c j b) (header x) <-> c = b /\ instantiate t b = x.
Proof.
  split.
  - intro ty. pose proof (proj1 (exact_wf t k c j b) (ex_intro _ _ ty)) as same.
    subst c. split;[reflexivity|].
    exact (proj1 (rigid _ _) (VIsDefEq_uniqU wf inj ctx (VIsDefEq_refl_l (reduce t k b j)) ty)).
  - intros [<- <-]. exact (VIsDefEq_refl_l (reduce t k c j)).
Qed.

Theorem cross_answer t u b d :
  VIsDefEqU E 0 [] (answer t b) (answer u d) <-> instantiate t b = instantiate u d.
Proof.
  split.
  - intro eq. apply (proj1 (rigid _ _)).
    exact (VIsDefEq_uniqU wf inj ctx (intro_answer t b)
      (VIsDefEq_refl_l (VIsDefEqU_of_r wf inj ctx eq (intro_answer u d)))).
  - intro eq. assert (same : answer t b = answer u d) by (unfold answer;now rewrite eq).
    rewrite same. exact (ex_intro _ _ (intro_answer u d)).
Qed.

Theorem compare_calls t u k c j b k' c' j' d :
  VIsDefEqU E 0 [] (term t k c j b) (term u k' c' j' d) <->
    c = b /\ c' = d /\ instantiate t b = instantiate u d.
Proof.
  split.
  - intros [A h].
    pose proof (proj1 (exact_wf u k' c' j' d)
        (ex_intro _ _ (VIsDefEq_refl_r h))) as good. subst c'.
    pose proof (VIsDefEqU_of_r wf inj ctx (ex_intro _ _ h)
      (VIsDefEq_refl_l (reduce u k' d j'))) as eq.
    destruct (proj1 (cross_type t _ k c j b) (VIsDefEq_refl_l eq))
      as [cb same]. auto.
  - intros [-> [-> same]].
    pose proof (reduce t k b j) as left.
    unfold answer in left. rewrite same in left.
    exists (header (instantiate u d)).
    exact (VDF_trans left (VDF_symm (reduce u k' d j'))).
Qed.

Theorem two_tests t u :
  (forall b, VIsDefEqU E 0 [] (answer t b) (answer u b)) <-> t = u.
Proof.
  split.
  - intro both. apply reconstruct;apply (proj1 (cross_answer _ _ _ _));apply both.
  - intros -> b. apply (proj2 (cross_answer _ _ _ _));reflexivity.
Qed.
End History.

Print Assumptions intro_answer.
Print Assumptions open_prop.
Print Assumptions body.
Print Assumptions minor.
Print Assumptions typable.
Print Assumptions exact_wf.
Print Assumptions reduce.
Print Assumptions rigid.
Print Assumptions cross_type.
Print Assumptions cross_answer.
Print Assumptions compare_calls.
Print Assumptions two_tests.
