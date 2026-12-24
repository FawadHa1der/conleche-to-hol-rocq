(** A computed index and a computed major. The two programs need
    only agree on their answers. They can have independent costs and
    different syntax. This theorem is about the seven-action history. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping TypingLemmas
  StrongTyping PatternConfluence EnvDeclTheory Inductive InjectivityPreservation.
From Joint Require Import Singleton ExecutableIota CallReader ArrowReader ArrowMachine
  PrefixMatchBridge PrefixMatchStream GenericRank LimitDecl LimitHistory LimitDependent
  LimitGate LimitTelescope TwinTyped TwinHead TwinStep TwinCore BodyChecks
  Arrows WeakHead LabelledProgram ReadSubBeta JointPatterns JointNormal JointRest
  SwitchKey SwitchTree SwitchImage SwitchTyping DecisionPaint DecisionCost
  DecisionTree DecisionActive DecisionTrace.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import NestedCore DecisionTyping DecisionIndex.

Definition node i t l r := spine v M l r i t.
Definition gate i t l r := TwinStep.call one select l r i t.

Lemma reading ps d i t l r D T L R :
  read ps d i = Some D -> read ps d t = Some T -> read ps d l = Some L ->
  read ps d r = Some R -> read ps d (gate i t l r) = Some (node D T L R).
Proof. intros ri rt rl rr. cbn [gate TwinStep.call read]. now rewrite ri,rt,rl,rr. Qed.

Section History.
Context {tr:list VDecl} {E:VEnv} (formed:chunks ds) (state:certified ds tr E).
Let wf := VEnvDeclsWF_to_VEnvWF (PrefixMatchBridge.history state).
Let inj := safe state.
Let info := TwinHead.recorded formed state (rec_present twin).
Let base := proj1 info.
Let head := proj1 (proj2 info).
Context {U:nat} {G:list VExpr} (ctx:VCtxWF E U G).

Lemma family : VHasType E U G (B v) (bTy v).
Proof. exact (@family_type E (knowsB base) U v I G). Qed.

Lemma result_type i t : VHasType E U G i (LimitDecl.T v) ->
  VHasType E U G t (VApp (B v) i) ->
  VIsDefEq E U G (VApp (VApp M i) t) goal (VSort VLZero).
Proof.
  intros idx maj. pose proof (VDF_beta (SwitchTyping.body formed state) idx) as eq.
  cbn in eq. rewrite vliftN_zero in eq.
  change (VIsDefEq E U G (VApp M i)
    (VLam (VApp (B v) i) goal) (VForallE (VApp (B v) i) (VSort VLZero))) in eq.
  exact (VDF_trans (VDF_appDF eq maj) (VDF_beta (@IotaRunTyped.truth_type E U _) maj)).
Qed.

Lemma intro_node i t l r :
  VHasType E U G i (LimitDecl.T v) -> VHasType E U G t (VApp (B v) i) ->
  VHasType E U G l goal -> VHasType E U G r goal ->
  VHasType E U G (node i t l r) goal.
Proof.
  intros idx maj left right.
  pose proof (@VHasType_const E U G nameF _ [v] head
    (Forall_cons v (I:vlevel_wf U v) (Forall_nil _)) eq_refl) as op.
  pose proof (VHasType_lam (@selector_type E U G v I) (@SwitchTyping.body tr E formed state U G)) as mot.
  pose proof (VHasType_app op mot) as f1.
  pose proof (VHasType_app f1 (VDF_defeqDF (VDF_symm (@at_minor tr E formed state U G true)) left)) as f2.
  pose proof (VHasType_app f2 (VDF_defeqDF (VDF_symm (@at_minor tr E formed state U G false)) right)) as f3.
  pose proof (VHasType_app f3 idx) as f4.
  cbn in f4. rewrite vliftN_zero in f4.
  destruct (TwinTyped.telescope wf inj head ctx (VHasType_app f4 maj)) as (_ & _ & _ & _ & _ & _ & ty).
  exact (VDF_defeqDF (result_type idx maj) ty).
Qed.

Theorem parts i t l r : VExprWF E U G (node i t l r) <->
  VHasType E U G i (LimitDecl.T v) /\ VHasType E U G t (VApp (B v) i) /\
  VHasType E U G l goal /\ VHasType E U G r goal.
Proof.
  split.
  - intros [A ty]. destruct (TwinTyped.telescope wf inj head ctx ty)
      as (_ & _ & left & right & idx & maj & _).
    exact (conj idx (conj maj (conj (VDF_defeqDF (at_minor formed state true) left)
      (VDF_defeqDF (at_minor formed state false) right)))).
  - intros (idx & maj & left & right). exists goal. exact (intro_node idx maj left right).
Qed.
End History.

Section Comparison.
Context {tr:list VDecl} {E:VEnv} (formed:chunks ds) (state:certified ds tr E).
Let wf := VEnvDeclsWF_to_VEnvWF (PrefixMatchBridge.history state).
Let inj := safe state.
Let base := proj1 (TwinHead.recorded formed state (rec_present twin)).
Context {U:nat}.
Let ctx : VCtxWF E U [] := I.

Lemma cast x y A : path ds x y -> VExprWF E U [] x -> VHasType E U [] y A ->
  VIsDefEq E U [] x y A.
Proof.
  intros r [B ty] target. refine (VIsDefEqU_of_r wf inj ctx _ target).
  exists B. exact (JointSafety.preserve formed state ctx (proj2 (paths E U [] _ _ _) r) ty).
Qed.

Lemma clash b c : VIsDefEqU E U [] (TwinTyped.tag c v) (TwinTyped.tag b v) -> b = c.
Proof.
  assert (diff : ~ VIsDefEqU E U [] (P v) (Q v)).
  { intro h. discriminate (proj1 (@projections_untyped_exact E U v wf inj I) h []). }
  destruct b,c;intro h;try reflexivity;exfalso;apply diff.
  - exact (VIsDefEqU_symm h).
  - exact h.
Qed.

Theorem agreement i t l r b c :
  path ds i (TwinTyped.tag c v) -> path ds t (TwinTyped.leaf b v) ->
  (VExprWF E U [] (node i t l r) <->
   VExprWF E U [] i /\ VExprWF E U [] t /\ b = c /\
   VHasType E U [] l goal /\ VHasType E U [] r goal).
Proof.
  intros ri rt. rewrite (parts formed state ctx). split.
  - intros (hi & ht & hl & hr).
    assert (wi : VExprWF E U [] i) by (eexists;exact hi).
    assert (wt : VExprWF E U [] t) by (eexists;exact ht).
    refine (conj wi (conj wt (conj _ (conj hl hr)))).
    pose proof (cast ri wi (index state U [] c)) as at_i.
    pose proof (cast rt wt (@constructor_type E base U [] b v I)) as at_t.
    pose proof (VDF_appDF (@family tr E formed state U []) at_i) as align.
    pose proof (VDF_defeqDF align ht) as h.
    pose proof (VIsDefEq_uniqU wf inj ctx h at_t) as same.
    pose proof (VIsDefEqU_of_l wf inj ctx same (VIsDefEq_refl_r align)) as eq.
    apply clash. exact (proj2 (TwinHead.across formed state (rec_present twin) ctx eq)).
  - intros (wi & wt & <- & hl & hr).
    pose proof (cast ri wi (index state U [] b)) as at_i.
    pose proof (cast rt wt (@constructor_type E base U [] b v I)) as at_t.
    pose proof (VDF_appDF (@family tr E formed state U []) at_i) as align.
    exact (conj (VIsDefEq_refl_l at_i)
      (conj (VDF_defeqDF (VDF_symm align) (VIsDefEq_refl_l at_t)) (conj hl hr))).
Qed.
End Comparison.

(** Raw paths of both programs suffice to instantiate the criterion.
    The executable and semantic binder depths may be chosen separately. *)
Theorem raw_agreement tr E U ps d i t l r D T L R b c :
  chunks ds -> certified ds tr E ->
  read ps d i = Some D -> read ps d t = Some T ->
  read ps d l = Some L -> read ps d r = Some R ->
  VRTClosure raw i (branch_index c) -> VRTClosure raw t (TwinStep.ctor b one) ->
  exists X, read ps d (gate i t l r) = Some X /\
    (VExprWF E U [] X <->
     VExprWF E U [] D /\ VExprWF E U [] T /\ b = c /\
     VHasType E U [] L goal /\ VHasType E U [] R goal).
Proof.
  intros formed state ri rt rl rr pi pt.
  exists (node D T L R). split;[exact (reading ri rt rl rr)|].
  destruct (@raw_reads ps d E U [] (rules ds) _ _ pi D ri) as [Y [ry sy]].
  destruct (@raw_reads ps d E U [] (rules ds) _ _ pt T rt) as [Z [rz sz]].
  assert (Y = TwinTyped.tag c v) by (destruct c;injection ry;auto).
  assert (Z = TwinTyped.leaf b v) by (destruct b;injection rz;auto).
  subst Y Z. exact (agreement formed state L R (proj1 (paths _ _ _ _ _ _) sy)
    (proj1 (paths _ _ _ _ _ _) sz)).
Qed.

Print Assumptions reading.
Print Assumptions family.
Print Assumptions result_type.
Print Assumptions intro_node.
Print Assumptions parts.
Print Assumptions cast.
Print Assumptions clash.
Print Assumptions agreement.
Print Assumptions raw_agreement.
