(** The predicate binder has a large domain, but its body P x is
    propositional. Check the use of x through two lifts and recover
    the index from any typing at a proposed header. *)
From Stdlib Require Import List Arith Bool.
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

From Joint Require Import PureMoreTrace PrefixMatchRead PrefixMatch PrefixMatchAlias
  DLeafDecl.
From Joint Require MotiveDeclExact ShapeDeclExact.

Lemma substitute t b p :
  vinst (open_tree t p) (TwinTyped.tag b v) p = branch t b.
Proof.
  revert p. induction t as [|x ix y iy];intro p.
  - cbn [open_tree]. unfold open_cell,cell_type. cbn [H vinst]. unfold vinstVar.
    rewrite !Nat.ltb_irrefl, !Nat.eqb_refl. destruct b;reflexivity.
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

Lemma cell_prop E G a z :
  VHasType E 0 G a (VSort VLZero) ->
  VHasType E 0 (a :: G) z (VSort VLZero) ->
  vlift a = z ->
  VHasType E 0 G (cell_type a z) (VSort VLZero).
Proof.
  intros dom lifted eq. apply MotiveDeclExact.implication;[exact dom|].
  pose proof (VHasType_forallE lifted (@VHasType_sort E 0 _ VLZero I)) as pred.
  set (P := VForallE z (VSort VLZero)).
  pose proof (@VDF_bvar E 0 _ _ _ (VLookupZero P (a::G))) as func.
  pose proof (@VDF_bvar E 0 _ _ _ (VLookupSucc P (VLookupZero a G))) as arg.
  rewrite eq in arg.
  pose proof (VHasType_app func arg) as app.
  exact (VDF_defeqDF (@VDF_sortDF E 0 _
    (VLIMax (VLIMax VLZero (VLSucc VLZero)) VLZero) VLZero
    (conj (conj I I) I) I (fun _ => eq_refl)) (VHasType_forallE pred app)).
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
  - apply cell_prop; [apply (DecisionChurch.domain formed state)
    |apply (DecisionChurch.domain formed state)|destruct b;reflexivity].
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
  - apply cell_prop.
    + exact (VHasType_app (@family_type E (knowsB base) 0 v I G) (@VDF_bvar E 0 _ _ _ look)).
    + exact (VHasType_app (@family_type E (knowsB base) 0 v I _) (@VDF_bvar E 0 _ _ _ (VLookupSucc _ look))).
    + reflexivity.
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

Lemma reduce t k b j : VIsDefEq E 0 [] (term t k b j b) (answer t b) (header t b).
Proof.
  exact (SyncTyping.cast formed state (route t k b j b) (typable t k b j) (intro_answer t b)).
Qed.

Lemma separate t b d : VIsDefEqU E 0 [] (header t b) (header t d) -> b = d.
Proof.
  unfold header. remember (fork t t) as shape. clear Heqshape.
  induction shape as [|x ix y iy];intro eq.
  - destruct (proj1 (VIsDefEqU_forallE_inv wf inj ctx eq)) as [u same].
    exact (@MotiveDeclExact.clash _ _ formed state _ _ (ex_intro _ _ same)).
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
  entry theorem BodyChecks.fresh [] (statement t d) (DLeafBase.gate t k c j b) :: ds.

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
Print Assumptions cell_prop.
Print Assumptions typable.
Print Assumptions exact_wf.
Print Assumptions reduce.
Print Assumptions separate.
Print Assumptions exact_type.
Print Assumptions exact_equal.
Print Assumptions exact_answer.
Print Assumptions extension.
