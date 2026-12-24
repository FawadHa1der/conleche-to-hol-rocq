(** The uniform decoration by B(i) preserves the index information
    in every nonempty finite arrow tree. Recover it along the left
    spine using the certified environment's product injectivity. *)
From Stdlib Require Import List Arith Bool.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping TypingLemmas
  StrongTyping PatternConfluence EnvDeclTheory Inductive InjectivityPreservation.
From Joint Require Import Singleton ExecutableIota CallReader ArrowReader ArrowMachine
  PrefixMatchBridge PrefixMatchStream LimitDecl LimitHistory LimitDependent
  LimitGate LimitTelescope TwinTyped TwinHead TwinStep TwinCore BodyChecks
  Arrows WeakHead LabelledProgram ReadSubBeta JointPatterns JointNormal JointRest
  SwitchKey SwitchTyping DecisionPaint DecisionCost DecisionTree DecisionActive
  DecisionTrace NestedCore JointRoute DecisionTyping DecisionIndex SyncTyping
  JointPublic DecisionChurch SyncSample ShapeBase.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require MotiveDecl.

From Joint Require Import PureMoreTrace PrefixMatchRead PrefixMatch PrefixMatchAlias
  ShapeDecl.
From Joint Require MotiveDeclExact.

Lemma substitute t b p :
  vinst (open_tree t p) (TwinTyped.tag b v) p = branch t b.
Proof.
  revert p. induction t as [|x ix y iy];intro p.
  - cbn [open_tree H vinst]. unfold vinstVar.
    rewrite Nat.ltb_irrefl, Nat.eqb_refl. destruct b;reflexivity.
  - cbn [open_tree vinst branch]. now rewrite ix,iy.
Qed.

Lemma lift_branch t b n p : vliftN n p (branch t b) = branch t b.
Proof.
  revert p. induction t as [|x ix y iy];intro p.
  - destruct b;reflexivity.
  - cbn [branch vliftN]. now rewrite ix,iy.
Qed.

Lemma instantiate_branch t b a p : vinst (branch t b) a p = branch t b.
Proof.
  revert p. induction t as [|x ix y iy];intro p.
  - destruct b;reflexivity.
  - cbn [branch vinst]. now rewrite ix,iy.
Qed.

Section History.
Context {tr:list VDecl} {E:VEnv} (formed:chunks ds) (state:certified ds tr E).
Let wf := VEnvDeclsWF_to_VEnvWF (PrefixMatchBridge.history state).
Let inj := safe state.
Let info := TwinHead.recorded formed state (rec_present twin).
Let base := proj1 info.
Let head := proj1 (proj2 info).
Let ctx : VCtxWF E 0 [] := I.


Lemma branch_prop t b G : VHasType E 0 G (branch t b) (VSort VLZero).
Proof.
  revert G. induction t as [|x ix y iy];intro G.
  - apply (DecisionChurch.domain formed state).
  - apply MotiveDeclExact.implication;auto.
Qed.

Lemma statement_prop t b : VHasType E 0 [] (header t b) (VSort VLZero).
Proof. apply branch_prop. Qed.

Lemma intro_answer t b : VHasType E 0 [] (answer t b) (header t b).
Proof.
  pose proof (VHasType_lam (branch_prop t b [])
    (@VDF_bvar E 0 _ _ _ (VLookupZero (branch t b) []))) as fn.
  unfold vlift in fn. rewrite lift_branch in fn. exact fn.
Qed.

Lemma open_prop t G p : VLookup G p (LimitDecl.T v) ->
   VHasType E 0 G (open_tree t p) (VSort VLZero).
Proof.
  revert G p. induction t as [|x ix y iy];intros G p look.
  - exact (VHasType_app (@family_type E (knowsB base) 0 v I G) (@VDF_bvar E 0 _ _ _ look)).
  - apply MotiveDeclExact.implication;[now apply ix|].
    apply iy. exact (VLookupSucc _ look).
Qed.

Lemma body t : VHasType E 0 [LimitDecl.T v]
  (VLam (H (VBVar 0)) (open_tree (fork t t) 1))
  (VForallE (H (VBVar 0)) (VSort VLZero)).
Proof.
  pose proof (VHasType_app (@family_type E (knowsB base) 0 v I _)
    (@VDF_bvar E 0 _ _ _ (VLookupZero (LimitDecl.T v) []))) as h.
  apply (VHasType_lam h). apply open_prop.
  exact (VLookupSucc (H (VBVar 0)) (VLookupZero (LimitDecl.T v) [])).
Qed.

Lemma minor t b : VIsDefEq E 0 [] (VApp (VApp (D t) (TwinTyped.tag b v)) (TwinTyped.leaf b v))
    (header t b) (VSort VLZero).
Proof.
  pose proof (VDF_beta (body t) (SwitchTyping.index state 0 [] b)) as e.
  pose proof (@constructor_type E base 0 [] b v I) as a.
  pose proof (branch_prop (fork t t) b [DecisionChurch.fibre b]) as f.
  pose proof (VDF_beta f a) as g.
  unfold vinst0 in g. rewrite instantiate_branch in g.
  unfold vinst0 in e. cbn [vinst] in e. rewrite substitute in e.
  destruct b;exact (VDF_trans (VDF_appDF e a) g).
Qed.

(** Sufficiency complements TwinTyped.telescope. The motive may
    depend on the constructor argument as well as its index. *)
Lemma saturated M l r i y :
  VHasType E 0 [] M (VForallE (LimitDecl.T v) (VForallE (H (VBVar 0)) (VSort VLZero))) ->
  VHasType E 0 [] l (VApp (VApp M (P v)) (L v)) ->
  VHasType E 0 [] r (VApp (VApp M (Q v)) (R v)) ->
  VHasType E 0 [] i (LimitDecl.T v) ->
  VHasType E 0 [] y (H i) ->
  VExprWF E 0 [] (spine v M l r i y).
Proof.
  intros m a c idx maj.
  pose proof (@VHasType_const E 0 [] nameF _ [v] head
    (Forall_cons v (I:vlevel_wf 0 v) (Forall_nil _)) eq_refl) as ft.
  pose proof (VHasType_app ft m) as f1. cbn in f1. rewrite !vliftN_zero in f1.
  pose proof (VHasType_app f1 a) as f2. cbn in f2. rewrite vinst_vliftN,vliftN_zero in f2.
  pose proof (VHasType_app f2 c) as f3. cbn in f3.
  pose proof (VHasType_app f3 idx) as f4. cbn in f4. rewrite vliftN_zero in f4.
  eexists. exact (VHasType_app f4 maj).
Qed.

Lemma typable t k b j : VExprWF E 0 [] (term t k b j b).
Proof.
  apply saturated.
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

Lemma reduce t k b j : VIsDefEq E 0 [] (term t k b j b) (answer t b) (header t b).
Proof.
  exact (SyncTyping.cast formed state (route t k b j b) (typable t k b j) (intro_answer t b)).
Qed.

Lemma separate t b d : VIsDefEqU E 0 [] (header t b) (header t d) -> b = d.
Proof.
  unfold header. remember (fork t t) as shape. clear Heqshape.
  induction shape as [|x ix y iy];intro eq.
  - exact (@MotiveDeclExact.clash _ _ formed state _ _ eq).
  - destruct (proj1 (VIsDefEqU_forallE_inv wf inj ctx eq)) as [u same].
    exact (ix (ex_intro _ (VSort u) same)).
Qed.

Theorem exact_type t k c j b d : VHasType E 0 [] (term t k c j b) (header t d) <-> c = b /\ c = d.
Proof.
  split.
  - intro ty. pose proof (proj1 (exact_wf t k c j b) (ex_intro _ _ ty)) as same.
    subst c. split;[reflexivity|]. exact (separate (VIsDefEq_uniqU wf inj ctx (VIsDefEq_refl_l (reduce t k b j)) ty)).
  - intros [<- <-]. exact (VIsDefEq_refl_l (reduce t k c j)).
Qed.

(** Even equality at some unspecified common type forces agreement. *)
Theorem exact_equal t k c j b d : VIsDefEqU E 0 [] (term t k c j b) (answer t d) <-> c = b /\ c = d.
Proof.
  split.
  - intro eq. apply (proj1 (exact_type t k c j b d)).
    exact (VIsDefEq_refl_l (VIsDefEqU_of_r wf inj ctx eq (intro_answer t d))).
  - intros [<- <-]. exists (header t c). apply reduce.
Qed.

Theorem exact_answer t b d : VIsDefEqU E 0 [] (answer t b) (answer t d) <-> b = d.
Proof.
  split.
  - intro eq. exact (separate (VIsDefEq_uniqU wf inj ctx (intro_answer t b)
      (VIsDefEq_refl_l (VIsDefEqU_of_r wf inj ctx eq (intro_answer t d))))).
  - intros ->. exact (ex_intro _ _ (intro_answer t d)).
Qed.

Definition insert t k c j b d :=
  entry theorem BodyChecks.fresh [] (statement t d) (ShapeBase.gate t k c j b) :: ds.

Theorem extension t k c j b d : c = b -> c = d ->
  let out := insert t k c j b d in
  chunks out /\ exists a F, certified out (a::tr) F /\ rebuild out = Some F /\
    corresponds out F /\ SingletonBridge.sound F.
Proof.
  intros same agree out.
  pose proof (proj2 (exact_type t k c j b d) (conj same agree)) as ty.
  set (sem := semantic BodyChecks.fresh 0 (header t d) (term t k c j b)).
  pose proof (proj1 (proj2 (PrefixMatchBridge.recover state))) as rel.
  assert (unused : find_decl BodyChecks.fresh ds = None) by reflexivity.
  destruct (@entry_valid theorem E sem wf ty (proj1 (all_names rel BodyChecks.fresh) unused))
    as [F [step sched]].
  split;[apply constant_ok;exact formed|].
  exists (result_decl theorem sem),F.
  assert (next : certified out (result_decl theorem sem::tr) F).
  { constructor.
    - exact (entry_scan theorem BodyChecks.fresh (term_read t k c j b) (header_read t d) (parsed state)).
    - exact (VEnvDeclsWF_decl step (PrefixMatchBridge.history state)).
    - exact (scheduled_declaration wf (safe state) step sched). }
  exact (conj next (PrefixMatchBridge.recover next)).
Qed.
End History.



Print Assumptions substitute.
Print Assumptions lift_branch.
Print Assumptions instantiate_branch.
Print Assumptions branch_prop.
Print Assumptions statement_prop.
Print Assumptions intro_answer.
Print Assumptions open_prop.
Print Assumptions body.
Print Assumptions minor.
Print Assumptions saturated.
Print Assumptions typable.
Print Assumptions exact_wf.
Print Assumptions reduce.
Print Assumptions separate.
Print Assumptions exact_type.
Print Assumptions exact_equal.
Print Assumptions exact_answer.
Print Assumptions extension.
