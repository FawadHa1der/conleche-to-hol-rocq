(** The same certified environment admits both fibres as propositions.
    Injectivity keeps the two fibres distinct. *)
From Stdlib Require Import List Arith Bool.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping TypingLemmas
  StrongTyping PatternConfluence EnvDeclTheory Inductive InjectivityPreservation.
From Joint Require Import Singleton ExecutableIota CallReader ArrowReader ArrowMachine
  PrefixMatchBridge PrefixMatchStream LimitDecl LimitHistory LimitDependent
  LimitGate LimitTelescope TwinTyped TwinHead TwinStep TwinCore BodyChecks
  Arrows WeakHead LabelledProgram ReadSubBeta JointPatterns JointNormal JointRest
  SwitchKey SwitchTyping DecisionPaint DecisionCost DecisionTree DecisionActive
  DecisionTrace NestedCore JointRoute DecisionTyping DecisionIndex SyncTyping
  JointPublic DecisionChurch SyncSample Motive.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import PureMoreTrace PrefixMatchRead PrefixMatch PrefixMatchAlias
  MotiveDecl.

Section History.
Context {tr:list VDecl} {E:VEnv} (formed:chunks ds) (state:certified ds tr E).
Let wf := VEnvDeclsWF_to_VEnvWF (PrefixMatchBridge.history state).
Let inj := safe state.
Let info := TwinHead.recorded formed state (rec_present twin).
Let base := proj1 info.
Let head := proj1 (proj2 info).
Let ctx : VCtxWF E 0 [] := I.

Lemma implication G X Y : VHasType E 0 G X (VSort VLZero) ->
  VHasType E 0 (X :: G) Y (VSort VLZero) ->
  VHasType E 0 G (VForallE X Y) (VSort VLZero).
Proof.
  intros dom cod.
  exact (VDF_defeqDF (@VDF_sortDF E 0 G (VLIMax VLZero VLZero) VLZero
    (conj I I) I (fun _ => eq_refl)) (VHasType_forallE dom cod)).
Qed.

Lemma statement_prop b : VHasType E 0 [] (header b) (VSort VLZero).
Proof.
  apply implication;apply (DecisionChurch.domain formed state).
Qed.

Lemma intro_answer b : VHasType E 0 [] (answer b) (header b).
Proof.
  pose proof (VHasType_lam (DecisionChurch.domain formed state [] b)
    (@VDF_bvar E 0 _ _ _ (VLookupZero (DecisionChurch.fibre b) []))) as fn.
  destruct b;exact fn.
Qed.

Lemma body : VHasType E 0 [LimitDecl.T v]
  (VLam (H (VBVar 0)) (VForallE (H (VBVar 1)) (H (VBVar 2))))
  (VForallE (H (VBVar 0)) (VSort VLZero)).
Proof.
  pose proof (VHasType_app (@family_type E (knowsB base) 0 v I _)
    (@VDF_bvar E 0 _ _ _ (VLookupZero (LimitDecl.T v) []))) as h.
  refine (VHasType_lam h (implication _ _)).
  - exact (VHasType_app (@family_type E (knowsB base) 0 v I _)
      (@VDF_bvar E 0 _ _ _ (VLookupSucc (H (VBVar 0)) (VLookupZero (LimitDecl.T v) [])))).
  - exact (VHasType_app (@family_type E (knowsB base) 0 v I _)
      (@VDF_bvar E 0 _ _ _ (VLookupSucc (H (VBVar 1))
        (VLookupSucc (H (VBVar 0)) (VLookupZero (LimitDecl.T v) []))))).
Qed.

Lemma minor b : VIsDefEq E 0 [] (VApp (VApp D (TwinTyped.tag b v)) (TwinTyped.leaf b v))
    (header b) (VSort VLZero).
Proof.
  pose proof (VDF_beta body (SwitchTyping.index state 0 [] b)) as e.
  pose proof (@constructor_type E base 0 [] b v I) as a.
  pose proof (implication (DecisionChurch.domain formed state [DecisionChurch.fibre b] b)
    (DecisionChurch.domain formed state [DecisionChurch.fibre b;DecisionChurch.fibre b] b)) as f.
  destruct b;exact (VDF_trans (VDF_appDF e a) (VDF_beta f a)).
Qed.

Lemma align k c : VIsDefEq E 0 [] (H (written k c)) (DecisionChurch.fibre c) (VSort VLZero).
Proof.
  exact (VDF_appDF (@SyncTyping.family tr E formed state 0 [])
    (SyncTyping.cast formed state (index_reduces k c)
      (ex_intro _ _ (index_typed state k c)) (SwitchTyping.index state 0 [] c))).
Qed.

Lemma clash b c : VIsDefEqU E 0 [] (DecisionChurch.fibre b) (DecisionChurch.fibre c) -> b = c.
Proof.
  intro eq.
  pose proof (VIsDefEqU_of_l wf inj ctx eq (DecisionChurch.domain formed state [] b)) as same.
  symmetry. exact (SyncTyping.clash state
    (proj2 (TwinHead.across formed state (rec_present twin) ctx same))).
Qed.

Lemma typable k b j : VExprWF E 0 [] (term k b j b).
Proof.
  pose proof (@VHasType_const E 0 [] nameF _ [v] head
    (Forall_cons v (I:vlevel_wf 0 v) (Forall_nil _)) eq_refl) as op.
  pose proof (VHasType_lam (@selector_type E 0 [] v I) body) as mot.
  pose proof (VHasType_app op mot) as f1.
  pose proof (VHasType_app f1 (VDF_defeqDF (VDF_symm (minor true)) (intro_answer true))) as f2.
  pose proof (VHasType_app f2 (VDF_defeqDF (VDF_symm (minor false)) (intro_answer false))) as f3.
  pose proof (VHasType_app f3 (index_typed state k b)) as f4.
  cbn in f4. rewrite vliftN_zero in f4.
  eexists. exact (VHasType_app f4 (VDF_defeqDF (VDF_symm (align k b)) (major_typed formed state j b))).
Qed.

Theorem exact_wf k c j b : VExprWF E 0 [] (term k c j b) <-> c = b.
Proof.
  split.
  - intros [A ty]. destruct (TwinTyped.telescope wf inj head ctx ty)
      as (_ & _ & _ & _ & _ & ht & _).
    exact (clash (VIsDefEq_uniqU wf inj ctx (VDF_defeqDF (align k c) ht)
      (major_typed formed state j b))).
  - intros ->. apply typable.
Qed.

Lemma reduce k b j : VIsDefEq E 0 [] (term k b j b) (answer b) (header b).
Proof.
  exact (SyncTyping.cast formed state (route k b j b) (typable k b j) (intro_answer b)).
Qed.

Lemma separate b d : VIsDefEqU E 0 [] (header b) (header d) -> b = d.
Proof.
  intros eq. destruct (proj1 (VIsDefEqU_forallE_inv wf inj ctx eq)) as [u same].
  exact (clash (ex_intro _ (VSort u) same)).
Qed.

Theorem exact_type k c j b d : VHasType E 0 [] (term k c j b) (header d) <-> c = b /\ c = d.
Proof.
  split.
  - intro ty. pose proof (proj1 (exact_wf k c j b) (ex_intro _ _ ty)) as same.
    subst c. split;[reflexivity|]. exact (separate (VIsDefEq_uniqU wf inj ctx (VIsDefEq_refl_l (reduce k b j)) ty)).
  - intros [<- <-]. exact (VIsDefEq_refl_l (reduce k c j)).
Qed.

(** Even equality at some unspecified common type forces agreement. *)
Theorem exact_equal k c j b d : VIsDefEqU E 0 [] (term k c j b) (answer d) <-> c = b /\ c = d.
Proof.
  split.
  - intro eq. apply (proj1 (exact_type k c j b d)).
    exact (VIsDefEq_refl_l (VIsDefEqU_of_r wf inj ctx eq (intro_answer d))).
  - intros [<- <-]. exists (header c). apply reduce.
Qed.

Theorem exact_answer b d : VIsDefEqU E 0 [] (answer b) (answer d) <-> b = d.
Proof.
  split.
  - intro eq. exact (separate (VIsDefEq_uniqU wf inj ctx (intro_answer b)
      (VIsDefEq_refl_l (VIsDefEqU_of_r wf inj ctx eq (intro_answer d))))).
  - intros ->. exact (ex_intro _ _ (intro_answer d)).
Qed.

Definition insert k c j b d :=
  entry theorem BodyChecks.fresh [] (statement d) (Motive.gate k c j b) :: ds.

Theorem extension k c j b d : c = b -> c = d ->
  let out := insert k c j b d in
  chunks out /\ exists a F, certified out (a::tr) F /\ rebuild out = Some F /\
    corresponds out F /\ SingletonBridge.sound F.
Proof.
  intros same agree out.
  pose proof (proj2 (exact_type k c j b d) (conj same agree)) as ty.
  set (sem := semantic BodyChecks.fresh 0 (header d) (term k c j b)).
  pose proof (proj1 (proj2 (PrefixMatchBridge.recover state))) as rel.
  assert (unused : find_decl BodyChecks.fresh ds = None) by reflexivity.
  destruct (@entry_valid theorem E sem wf ty (proj1 (all_names rel BodyChecks.fresh) unused))
    as [F [step sched]].
  split;[apply constant_ok;exact formed|].
  exists (result_decl theorem sem),F.
  assert (next : certified out (result_decl theorem sem::tr) F).
  { constructor.
    - exact (entry_scan theorem BodyChecks.fresh (term_read k c j b) (header_read d) (parsed state)).
    - exact (VEnvDeclsWF_decl step (PrefixMatchBridge.history state)).
    - exact (scheduled_declaration wf (safe state) step sched). }
  exact (conj next (PrefixMatchBridge.recover next)).
Qed.
End History.

Print Assumptions implication.
Print Assumptions statement_prop.
Print Assumptions intro_answer.
Print Assumptions body.
Print Assumptions minor.
Print Assumptions align.
Print Assumptions clash.
Print Assumptions typable.
Print Assumptions exact_wf.
Print Assumptions reduce.
Print Assumptions separate.
Print Assumptions exact_type.
Print Assumptions exact_equal.
Print Assumptions exact_answer.
Print Assumptions extension.
