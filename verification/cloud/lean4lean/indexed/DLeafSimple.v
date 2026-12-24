(** A converse for the arbitrary arrow-tree embedding in the
    certified environment. Each atom chooses its own Boolean fibre.
    Source conversion identifies exactly equal labelled trees. *)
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

From Joint Require Import Universal Arrows.
From Joint Require DLeafPattern.

Section Labels.
Variable bit : nat -> bool.

Fixpoint classify (t:Arrows.tree) : formula :=
  match t with
  | Arrows.leaf i => point (bit i)
  | arr l r => arrow (classify l) (classify r)
  end.
Definition compatible t u := classify t = classify u.
Definition tag i := DecisionChurch.fibre (bit i).
Definition val t := denote (classify t).
Definition telescope (G:list Arrows.tree) := map val G.
Fixpoint translate (t:tm Arrows.tree) : VExpr :=
  match t with
  | var i => VBVar i
  | lam x b => VLam (val x) (translate b)
  | app f x => VApp (translate f) (translate x)
  end.

Lemma through_tree t p : (forall i, p i = tag i) -> read_tree p t = val t.
Proof.
  intro ok. induction t as [i|l il r ir];[apply ok|].
  cbn [read_tree]. rewrite il,ir. unfold vlift,val. now rewrite stable.
Qed.

Lemma through_term t p : (forall i, p i = tag i) -> labelled p t = translate t.
Proof.
  revert p. induction t as [i|a b ih|f il x ir];intros p ok;[reflexivity| |].
  - cbn [labelled translate]. rewrite (through_tree a ok).
    f_equal. apply ih. intro i. unfold shift_leaves. rewrite ok. unfold tag. destruct (bit i);reflexivity.
  - cbn [labelled translate]. now rewrite il,ir.
Qed.

Lemma at_slot G i t : nth_error G i = Some t ->
  VLookup (telescope G) i (val t).
Proof.
  revert i. induction G as [|x G ih];intros [|i] h;try discriminate.
  - injection h as ->. pose proof (VLookupZero (val t) (telescope G)) as z.
    unfold vlift,val in z. rewrite stable in z. exact z.
  - pose proof (VLookupSucc (val x) (ih i h)) as z.
    unfold vlift,val in z. rewrite stable in z. exact z.
Qed.

Lemma from_slot G i A : VLookup (telescope G) i A -> exists t, nth_error G i = Some t.
Proof.
  revert i A. induction G as [|x G ih];intros i A h;[inversion h|].
  change (VLookup (val x :: telescope G) i A) in h.
  inversion h;subst;[now exists x|]. cbn. eapply ih; eassumption.
Qed.

Section History.
Context {tr:list VDecl} {E:VEnv} (formed:chunks ds) (state:certified ds tr E).
Let wf := VEnvDeclsWF_to_VEnvWF (PrefixMatchBridge.history state).
Let inj := safe state.

Lemma valid G : VCtxWF E 0 (telescope G).
Proof.
  induction G as [|x G ih];[exact I|].
  exact (vctx_cons ih (proposition formed state (classify x) _)).
Qed.

Theorem sound G t T : typed compatible G t T ->
  VHasType E 0 (telescope G) (translate t) (val T).
Proof.
  intro typ. induction typ.
  - exact (@VDF_bvar E 0 _ _ _ (@at_slot G i T H)).
  - exact (VHasType_lam (proposition formed state (classify A) _) IHtyp).
  - change (VHasType E 0 (telescope G) (translate f) (VForallE (val A) (val B))) in IHtyp1.
    pose proof (VHasType_app IHtyp1 IHtyp2) as a.
    unfold vinst0,val in a. rewrite DLeafPattern.fixed in a. exact a.
  - unfold compatible in H. unfold val. now rewrite <-H.
Qed.

Theorem recover G t :
  VExprWF E 0 (telescope G) (translate t) -> exists T, typed compatible G t T.
Proof.
  revert G. induction t as [i|a b ih|f jf x jx];intros G [A ty].
  - destruct (VHasType_bvar_inv wf (valid G) ty) as [B look].
    destruct (@from_slot G i B look) as [u hit]. exists u. exact (Arrows.lookup _ _ _ _ hit).
  - destruct (VHasType_lam_inv wf (valid G) ty) as [_ [B body]].
    destruct (ih (a::G) (ex_intro _ B body)) as [T d]. exists (arr a T). now apply introT.
  - destruct (VHasType_app_inv wf (valid G) ty) as [D [R [fn arg]]].
    destruct (jf G (ex_intro _ _ fn)) as [F d],(jx G (ex_intro _ _ arg)) as [X e].
    pose proof (VIsDefEq_uniqU wf inj (valid G) (sound d) fn) as pi.
    destruct F as [i|l r].
    + exfalso. exact (DecisionRigid.no_pi formed state (valid G) pi).
    + destruct (proj1 (VIsDefEqU_forallE_inv wf inj (valid G) pi)) as [u dom].
      pose proof (VDF_defeqDF (VDF_symm dom) arg) as right.
      exists r. eapply elimT;[exact d|]. eapply changeT;[exact e|].
      exact (proj1 (DLeafAlgebra.free formed state _ _ (valid G))
        (VIsDefEq_uniqU wf inj (valid G) (sound e) right)).
Qed.

Theorem exact_type G t T :
  VHasType E 0 (telescope G) (labelled tag t) (read_tree tag T) <->
  typed compatible G t T.
Proof.
  rewrite (through_tree T (fun i => eq_refl)),(through_term t (fun i => eq_refl)).
  split;[|apply sound].
  intro ty. destruct (@recover G t (ex_intro _ _ ty)) as [U h].
  eapply changeT;[exact h|].
  exact (proj1 (DLeafAlgebra.free formed state _ _ (valid G))
    (VIsDefEq_uniqU wf inj (valid G) (sound h) ty)).
Qed.
End History.
End Labels.

Print Assumptions through_tree.
Print Assumptions through_term.
Print Assumptions at_slot.
Print Assumptions from_slot.
Print Assumptions valid.
Print Assumptions sound.
Print Assumptions recover.
Print Assumptions exact_type.
